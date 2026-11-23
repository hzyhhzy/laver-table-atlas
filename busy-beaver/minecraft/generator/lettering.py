"""Block lettering for the compact Laver machine in its parked 26.3 world."""

TITLE = 'LAVER TABLE q(5)'
SUBTITLE = '27-STATE TURING MACHINE'
URL = 'github.com/hzyhhzy/laver-table-atlas'

# Pixel rows are written as they are read from the front. Glyphs occupy whole
# vanilla blocks. The lowercase link has real ascenders and descenders.
DISPLAY = {
    'A': '.###./#...#/#...#/#####/#...#/#...#/#...#',
    'B': '####./#...#/#...#/####./#...#/#...#/####.',
    'E': '#####/#..../#..../####./#..../#..../#####',
    'L': '#..../#..../#..../#..../#..../#..../#####',
    'R': '####./#...#/#...#/####./#.#../#..#./#...#',
    'T': '#####/..#../..#../..#../..#../..#../..#..',
    'V': '#...#/#...#/#...#/#...#/#...#/.#.#./..#..',
    'q': '...../...../.####/#...#/#...#/.####/....#/....#',
    '5': '#####/#..../#..../####./....#/....#/####.',
    '(': '..#/.#./#../#../#../.#./..#',
    ')': '#../.#./..#/..#/..#/.#./#..',
}
SMALL = {
    'A': '.#./#.#/###/#.#/#.#', 'B': '##./#.#/##./#.#/##.',
    'C': '.##/#../#../#../.##', 'D': '##./#.#/#.#/#.#/##.',
    'E': '###/#../##./#../###', 'F': '###/#../##./#../#..',
    'G': '.##/#../#.#/#.#/.##', 'H': '#.#/#.#/###/#.#/#.#',
    'I': '###/.#./.#./.#./###', 'K': '#.#/#.#/##./#.#/#.#',
    'L': '#../#../#../#../###', 'M': '#...#/##.##/#.#.#/#...#/#...#',
    'N': '#..#/##.#/#.##/#..#/#..#', 'O': '.#./#.#/#.#/#.#/.#.',
    'P': '##./#.#/##./#../#..', 'R': '##./#.#/##./#.#/#.#',
    'S': '.##/#../.#./..#/##.', 'T': '###/.#./.#./.#./.#.',
    'U': '#.#/#.#/#.#/#.#/###', 'W': '#...#/#...#/#.#.#/##.##/#...#',
    '2': '##./..#/.#./#../###', '7': '###/..#/.#./.#./.#.',
    '-': '.../.../###/.../...', '/': '..#/..#/.#./#../#..',
}
LINK = {
    'a': '.../.../##./..#/.##/#.#/.##/...',
    'b': '#../#../##./#.#/#.#/#.#/##./...',
    'c': '.../.../.##/#../#../#../.##/...',
    'e': '.../.../.#./#.#/###/#../.##/...',
    'g': '.../.../.##/#.#/#.#/.##/..#/##.',
    'h': '#../#../##./#.#/#.#/#.#/#.#/...',
    'i': '#/./#/#/#/#/#/.',
    'l': '#./#./#./#./#./#./.#/..',
    'm': '...../...../####./#.#.#/#.#.#/#.#.#/#.#.#/.....',
    'o': '.../.../.#./#.#/#.#/#.#/.#./...',
    'r': '.../.../#.#/##./#../#../#../...',
    's': '.../.../.##/#../.#./..#/##./...',
    't': '.#./.#./###/.#./.#./.#./..#/...',
    'u': '.../.../#.#/#.#/#.#/#.#/.##/...',
    'v': '.../.../#.#/#.#/#.#/#.#/.#./...',
    'y': '.../.../#.#/#.#/#.#/.##/..#/##.',
    'z': '.../.../###/..#/.#./#../###/...',
    '.': '././././././#/.', '-': '.../.../.../.../###/.../.../...',
    '/': '..#/..#/..#/.#./.#./#../#../...',
}

INK = 'gray_concrete'
WHITE = 'white_concrete'
SEA = 'light_blue_concrete'
COPPER = 'orange_concrete'
RIM = 'cyan_terracotta'

# All nine labels are below the underside of the machine. Their pointers end
# in the empty border too, including alongside the shuttle's full travel.
LABEL_Y = 50
TITLE_X = 166
MODULES = (
    ((268, 285), ('RULE ROM',),     COPPER, ('top',     0, 3)),
    ((187, 270), ('STATE REG',),    COPPER, ('bottom',  8, 4)),
    ((187, 230), ('TIMING',),       COPPER, ('bottom', -5, 4)),
    ((268, 255), ('DOCK',),         SEA,    ('top',     4, 4)),
    ((239, 182), ('COBBLE', 'GEN'), SEA,    ('left',    4, 3)),
    ((216, 180), ('SHUTTLE',),      SEA,    ('left',    4, 3)),
    ((266, 186), ('R/W', 'HEAD'),   SEA,    ('left',    5, 3)),
    ((281, 259), ('TAPE',),         SEA,    ('right',   3, 3)),
    ((301, 186), ('END', 'STOP'),   SEA,    ('left',    9, 3)),
)


def glyphs(text, font):
    pen = 0
    pixels = []
    for character in text:
        if character == ' ':
            pen += 3
            continue
        rows = font[character].split('/')
        width = len(rows[0])
        if any(len(row) != width for row in rows):
            raise ValueError(('invalid glyph', character))
        pixels.extend((pen + u, -v, character) for v, row in enumerate(rows)
                      for u, p in enumerate(row) if p == '#')
        pen += width + 1
    return pen - 1, pixels


def exhibit_blocks(columns=41):
    blocks = {}

    def plaque(face, center, width, height, layers, accent, pin=None, mast=False):
        x, y, z = center
        half = width // 2
        # Each pixel is an inlay. There is no second wall hidden behind the letters.
        panel = {}
        for v in range(height):
            for u in range(-half, half + 1):
                if abs(u) == half and v in (0, height - 1):
                    continue
                panel[u, v] = INK
        if mast:
            for u in range(-half + 1, half):
                panel[u, height - 1] = RIM
            for u in range(-half + 2, -half + 8):
                panel[u, height - 1] = accent
        else:
            for u in range(-half + 1, -half + 4):
                panel[u, 0] = accent
        if pin:
            side, along, length = pin
            u, v, du, dv = {'top': (along, height - 1, 0, 1),
                            'bottom': (along, 0, 0, -1),
                            'left': (-half, along, -1, 0),
                            'right': (half, along, 1, 0)}[side]
            for step in range(1, length + 1):
                panel[u + step * du, v + step * dv] = accent if step == length else RIM
        for text, font, top, material in layers:
            text_width, pixels = glyphs(text, font)
            for u, v, ch in pixels:
                pos = u - text_width // 2, top + v
                if pos not in panel:
                    raise ValueError(('letter outside its frame', text, pos))
                panel[pos] = material(ch) if callable(material) else material
        for (u, v), block in panel.items():
            p = (x, y + v, z - u) if face == 'east' else (x - v, y, z - u)
            if p in blocks:
                raise ValueError(('intersecting labels', p))
            blocks[p] = block

    title_width = max(glyphs(TITLE, DISPLAY)[0], glyphs(SUBTITLE, SMALL)[0]) + 10
    plaque('east', (TITLE_X, 108, 255), title_width, 21,
           [(TITLE, DISPLAY, 17, lambda c: 'ochre_froglight[axis=y]' if c in 'q(5)' else 'pearlescent_froglight[axis=y]'),
            (SUBTITLE, SMALL, 7, WHITE)], SEA, mast=True)
    plaque('east', (TITLE_X, 95, 255), glyphs(URL, LINK)[0] + 6, 11,
           [(URL, LINK, 9, 'smooth_quartz')], COPPER, mast=True)
    head_shift = columns // 2 - 20
    end_shift = columns - 41
    moving_labels = {('R/W', 'HEAD'): head_shift, ('END', 'STOP'): end_shift,
                     ('TAPE',): (head_shift + end_shift) // 2}
    for (x, z), lines, accent, pin in MODULES:
        width = max(glyphs(line, SMALL)[0] for line in lines) + 5
        height = 6 * len(lines) + 2
        plaque('up', (x + moving_labels.get(lines, 0), LABEL_Y, z), width, height,
               [(s, SMALL, height - 2 - 6 * i, WHITE) for i, s in enumerate(lines)],
               accent, pin=pin)
    return blocks
