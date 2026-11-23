"""Read both built files back independently and compare the parked worlds, including the boat."""

import argparse
import gzip
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import zlib

import nbtlib as n
import numpy as np

from formats import BOAT_POS, DATA_VERSION, WORLD
from model import build_model


def material(tag, key, props):
    name = str(tag[key]).removeprefix('minecraft:')
    values = tag.get(props, {})
    return name + ('[' + ','.join(f'{k}={values[k]}' for k in sorted(values)) + ']' if values else '')


def tiles_at(entries, origin=(0, 0, 0)):
    return {tuple(int(e[k]) + d for k, d in zip('xyz', origin)): {k: v for k, v in e.items() if k not in ('x', 'y', 'z')}
            for e in entries}


def read_schematic(path, origin):
    f = n.load(path)
    if f['MinecraftDataVersion'] != DATA_VERSION or len(f['Regions']) != 1:
        raise ValueError('Unexpected schematic version or region count')
    region = f['Regions']['Machine']
    palette = [material(t, 'Name', 'Properties') for t in region['BlockStatePalette']]
    sx, sy, sz = (int(region['Size'][k]) for k in 'xyz')
    bits = max(2, (len(palette) - 1).bit_length())
    words = np.append(region['BlockStates'].astype(np.uint64), np.uint64(0))
    index, shift = np.divmod(np.arange(sx * sy * sz, dtype=np.uint64) * bits, 64)
    ids = ((words[index] >> shift) | (words[index + 1] << (64 - shift))) & (2**bits - 1)
    blocks = {}
    for i in np.flatnonzero(ids != palette.index('air')):
        y, rest = divmod(int(i), sx * sz)
        z, x = divmod(rest, sx)
        blocks[origin[0] + x, origin[1] + y, origin[2] + z] = palette[ids[i]]
    return blocks, tiles_at(region['TileEntities'], origin), region['Entities']


def chunks(region):
    for slot in range(1024):
        sector = int.from_bytes(region[4*slot:4*slot+3], 'big') * 4096
        if sector:
            size = int.from_bytes(region[sector:sector+4], 'big')
            if region[sector+4] != 2:
                raise ValueError('Unexpected Anvil compression type')
            yield n.File.parse(BytesIO(zlib.decompress(region[sector+5:sector+4+size])))


def read_save(path):
    blocks, tiles, entities = {}, {}, []
    with ZipFile(path) as archive:
        if archive.testzip() is not None:
            raise ValueError('Save ZIP failed its CRC check')
        level = n.File.parse(BytesIO(gzip.decompress(archive.read(WORLD + '/level.dat'))))['Data']
        if level['GameType'] != 1 or level['DataVersion'] != DATA_VERSION or 'Player' in level:
            raise ValueError('Expected a fresh creative Java 26.3 save')
        for name in archive.namelist():
            if not name.endswith('.mca'):
                continue
            for chunk in chunks(archive.read(name)):
                if '/entities/' in name:
                    entities.extend(chunk['Entities'])
                    continue
                tiles.update(tiles_at(chunk['block_entities']))
                x, z = 16 * int(chunk['xPos']), 16 * int(chunk['zPos'])
                for sec in chunk['sections']:
                    states = sec['block_states']
                    palette = [material(t, 'id', 'properties') for t in states['palette']]
                    if palette == ['air']:
                        continue
                    width = max(4, (len(palette) - 1).bit_length())
                    per_long = 64 // width
                    words = states.get('data', ())
                    y = 16 * int(sec['Y'])
                    for i in range(4096):
                        word, slot = divmod(i, per_long)
                        idx = (int(words[word]) >> (slot * width)) & ((1 << width) - 1) if len(palette) > 1 else 0
                        if palette[idx] != 'air':
                            blocks[x+i%16, y+i//256, z+(i//16)%16] = palette[idx]
    return blocks, tiles, entities


def verify(directory):
    name = 'laver-q5-27-java-26.3'
    model, signs = build_model()
    origin = tuple(map(min, zip(*model)))
    schematic, labels, relative_entities = read_schematic(directory / (name + '.litematic'), origin)
    world, tiles, entities = read_save(directory / (name + '-world.zip'))
    if schematic != model or world != model or labels != tiles:
        raise ValueError('Block states or block entities differ')
    if {p for p, e in tiles.items() if e['id'] == 'minecraft:sign'} != signs.keys():
        raise ValueError('Sign positions differ')
    for pos, rows in signs.items():
        if any(list(tiles[pos][side]['messages']) != rows for side in ('front_text', 'back_text')):
            raise ValueError(f'Incorrect sign at {pos}')
    for items, offset in [(entities, (0, 0, 0)), (relative_entities, origin)]:
        if len(items) != 1 or items[0]['id'] != 'minecraft:oak_boat':
            raise ValueError('Expected a single oak boat')
        if any(abs(real + d - expected) > 1e-8 for real, d, expected in zip(items[0]['Pos'], offset, BOAT_POS)):
            raise ValueError('Boarding boat is out of place')
    print(f'Both files match: {len(model):,} blocks, {len(signs)} two-sided signs, one boarding boat.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', nargs='?', type=Path, default=Path(__file__).resolve().parents[1] / '.build')
    verify(parser.parse_args().directory)
