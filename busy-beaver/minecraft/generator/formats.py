"""Serialize one parked build to Litematica v7 and to a Java 26.3 Anvil save."""

from collections import defaultdict
from copy import deepcopy
import gzip
from io import BytesIO
from pathlib import Path
import struct
from uuid import NAMESPACE_URL, uuid5
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
import zlib

import nbtlib as n


DATA_VERSION = 5023
WORLD = 'Stone Sweep Laver 27 - Compact'
BOAT_POS = (236.05, 57.9375, 232.75)
HERE = Path(__file__).resolve().parent


def binary(tag):
    stream = BytesIO()
    n.File(tag).write(stream)
    return stream.getvalue()


def xyz(values):
    return n.Compound({k: n.Int(v) for k, v in zip('xyz', values)})


def palette_tag(material, *, anvil=False):
    name, _, props = material.partition('[')
    tag = n.Compound({'id' if anvil else 'Name': n.String('minecraft:' + name)})
    if props:
        fields = (pair.split('=') for pair in props.rstrip(']').split(','))
        tag['properties' if anvil else 'Properties'] = n.Compound({k: n.String(v) for k, v in fields})
    return tag


def longs(unsigned):
    return n.LongArray([v if v < 1 << 63 else v - (1 << 64) for v in unsigned])


def tile_entities(blocks, signs):
    tiles = {}
    for pos, state in blocks.items():
        if pos in signs:
            face = n.Compound({'has_glowing_text': n.Byte(1), 'color': n.String('white'),
                               'messages': n.List[n.String](signs[pos])})
            tiles[pos] = n.Compound({'id': n.String('minecraft:sign'), 'components': n.Compound(),
                                     'is_waxed': n.Byte(1), 'front_text': face, 'back_text': deepcopy(face)})
        elif state.startswith('comparator['):
            tiles[pos] = n.Compound({'id': n.String('minecraft:comparator'), 'components': n.Compound(),
                                     'OutputSignal': n.Int(0)})
    return tiles


def boat(origin):
    uid = uuid5(NAMESPACE_URL, 'https://github.com/hzyhhzy/laver-table-atlas#boarding-boat')
    return n.Compound({'id': n.String('minecraft:oak_boat'),
                       'UUID': n.IntArray(struct.unpack('>4i', uid.bytes)),
                       'Pos': n.List[n.Double]([v - a for v, a in zip(BOAT_POS, origin)]),
                       'Motion': n.List[n.Double]([0, 0, 0]), 'Rotation': n.List[n.Float]([0, 0]),
                       'Tags': n.List[n.String](['stone_sweep_seat']), 'Air': n.Short(300),
                       'Fire': n.Short(0), 'OnGround': n.Byte(1), 'PortalCooldown': n.Int(0),
                       'Invulnerable': n.Byte(0), 'fall_distance': n.Double(0)})


def schematic(blocks, tiles):
    axes = list(zip(*blocks))
    origin = tuple(map(min, axes))
    sx, sy, sz = (max(axis) - min(axis) + 1 for axis in axes)
    volume = sx * sy * sz
    materials = ['air', *sorted(set(blocks.values()))]
    ids = {name: i for i, name in enumerate(materials)}
    bits = max(2, (len(materials) - 1).bit_length())
    words = [0] * ((volume * bits + 63) // 64)
    def local(p):
        return tuple(v - a for v, a in zip(p, origin))

    for pos, name in blocks.items():
        x, y, z = local(pos)
        i, shift = divmod((x + sx * (z + sz * y)) * bits, 64)
        words[i] |= (ids[name] << shift) & ((1 << 64) - 1)
        if shift + bits > 64:
            words[i + 1] |= ids[name] >> (64 - shift)
    region = n.Compound({'Position': xyz((0, 0, 0)), 'Size': xyz((sx, sy, sz)),
                         'BlockStatePalette': n.List[n.Compound]([palette_tag(s) for s in materials]),
                         'BlockStates': longs(words), 'Entities': n.List[n.Compound]([boat(origin)]),
                         'PendingBlockTicks': n.List(), 'PendingFluidTicks': n.List(),
                         'TileEntities': n.List[n.Compound]([n.Compound(dict(t) | xyz(local(p)))
                                                           for p, t in sorted(tiles.items())])})
    meta = n.Compound({'Name': n.String('27-State Turing Machine | Laver Table q(5)'),
                       'Author': n.String(''), 'Description': n.String('Java 26.3 | github.com/hzyhhzy/laver-table-atlas'),
                       'TimeCreated': n.Long(0), 'TimeModified': n.Long(0), 'RegionCount': n.Int(1),
                       'TotalVolume': n.Int(volume), 'TotalBlocks': n.Int(len(blocks)),
                       'EnclosingSize': xyz((sx, sy, sz))})
    return gzip.compress(binary({'MinecraftDataVersion': n.Int(DATA_VERSION), 'Version': n.Int(7),
                                 'SubVersion': n.Int(1), 'Metadata': meta,
                                 'Regions': n.Compound({'Machine': region})}), mtime=0)


def section(y, cells):
    palette = ['air', *sorted(set(cells.values()))] if len(cells) < 4096 else sorted(set(cells.values()))
    states = n.Compound({'palette': n.List[n.Compound]([palette_tag(s, anvil=True) for s in palette])})
    if len(palette) > 1:
        ids = {name: i for i, name in enumerate(palette)}
        bits = max(4, (len(palette) - 1).bit_length())
        per_word = 64 // bits  # Anvil pads each long; Litematica packs straight across boundaries.
        words = [0] * ((4096 + per_word - 1) // per_word)
        for index, material in cells.items():
            i, slot = divmod(index, per_word)
            words[i] |= ids[material] << (slot * bits)
        states['data'] = longs(words)
    return n.Compound({'Y': n.Byte(y), 'block_states': states,
                       'biomes': n.Compound({'palette': n.List[n.String](['minecraft:plains'])})})


def regions(chunks):
    grouped = defaultdict(dict)
    for (x, z), chunk in chunks.items():
        grouped[x // 32, z // 32][x % 32 + 32 * (z % 32)] = chunk
    for (rx, rz), slots in sorted(grouped.items()):
        data = bytearray(8192)  # Sector offsets, then zero timestamps.
        for slot, chunk in sorted(slots.items()):
            payload = b'\x02' + zlib.compress(binary(chunk))
            record = struct.pack('>I', len(payload)) + payload
            size = (len(record) + 4095) // 4096
            offset = len(data) // 4096
            data[slot * 4:slot * 4 + 4] = (offset << 8 | size).to_bytes(4, 'big')
            data.extend(record.ljust(size * 4096, b'\0'))
        yield f'r.{rx}.{rz}.mca', bytes(data)


def world_files(blocks, tiles):
    def dat(tag):
        return gzip.compress(binary(tag), mtime=0)

    for source, path in [('level.snbt', 'level.dat'), ('world-gen.snbt', 'data/minecraft/world_gen_settings.dat')]:
        yield path, dat(n.parse_nbt((HERE / source).read_text(encoding='utf-8')))
    for key, body in [('game_rules', {'minecraft:respawn_radius': n.Int(0), 'minecraft:advance_time': n.Byte(0)}),
                      ('world_clocks', {'minecraft:overworld': n.Compound({'total_ticks': n.Long(1000)})})]:
        yield f'data/minecraft/{key}.dat', dat({'DataVersion': n.Int(DATA_VERSION), 'data': n.Compound(body)})

    chunks = defaultdict(lambda: defaultdict(dict))
    by_chunk = defaultdict(list)
    for (x, y, z), material in blocks.items():
        chunks[x // 16, z // 16][y // 16][(y % 16) * 256 + (z % 16) * 16 + x % 16] = material
    for p, tile in sorted(tiles.items()):
        by_chunk[p[0] // 16, p[2] // 16].append(n.Compound(dict(tile) | xyz(p)))
    terrain = {}
    for (x, z), layers in chunks.items():
        terrain[x, z] = n.Compound({'DataVersion': n.Int(DATA_VERSION), 'Status': n.String('minecraft:full'),
                                    'xPos': n.Int(x), 'yPos': n.Int(-4), 'zPos': n.Int(z),
                                    'LastUpdate': n.Long(0), 'InhabitedTime': n.Long(0),
                                    'structures': n.Compound({'starts': n.Compound(), 'References': n.Compound()}),
                                    'sections': n.List[n.Compound]([section(y, layers.get(y, {})) for y in range(-4, 20)]),
                                    'block_entities': n.List[n.Compound](by_chunk[x, z]),
                                    'block_ticks': n.List(), 'fluid_ticks': n.List()})
    # Height maps and lighting are derived by Minecraft when the chunks first load.
    folder = 'dimensions/minecraft/overworld'
    for name, data in regions(terrain):
        yield f'{folder}/region/{name}', data
    x, _, z = BOAT_POS
    chunk = int(x // 16), int(z // 16)
    entities = n.Compound({'DataVersion': n.Int(DATA_VERSION), 'Position': n.IntArray(chunk),
                           'Entities': n.List[n.Compound]([boat((0, 0, 0))])})
    for name, data in regions({chunk: entities}):
        yield f'{folder}/entities/{name}', data


def save_world(path, blocks, tiles):
    with ZipFile(path, 'w') as out:
        for name, data in world_files(blocks, tiles):
            member = ZipInfo(f'{WORLD}/{name}', (1980, 1, 1, 0, 0, 0))
            member.create_system = 3
            member.external_attr = 0o100644 << 16
            out.writestr(member, data, compress_type=ZIP_DEFLATED, compresslevel=9)
