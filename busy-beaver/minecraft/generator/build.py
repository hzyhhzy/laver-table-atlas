"""Build a playable save and a Litematica projection from the same block model."""

import argparse
from pathlib import Path

from formats import save_world, schematic, tile_entities
from model import build_model


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path(__file__).resolve().parents[1] / '.build',
                        help='Output directory (default: .build next to the Minecraft README)')
    args = parser.parse_args()
    blocks, signs = build_model()
    tiles = tile_entities(blocks, signs)
    args.output.mkdir(exist_ok=True, parents=True)
    name = 'laver-q5-27-java-26.3'
    projection = args.output / (name + '.litematic')
    world = args.output / (name + '-world.zip')
    projection.write_bytes(schematic(blocks, tiles))
    save_world(world, blocks, tiles)
    print(f'{len(blocks):,} blocks, {len(signs)} signs and one boat')
    print(projection)
    print(world)


if __name__ == '__main__':
    main()
