"""ASCII table of the order-2 Hilbert indices for lesson `mapping_sphere_s2` (row y = 0 at the bottom); columns are computed."""


def d2xy(order, d):
    x = y = 0
    s = 1
    while s < 2 ** order:
        rx = (d >> 1) & 1
        ry = (d ^ rx) & 1
        if ry == 0:
            if rx == 1:
                x, y = s - 1 - x, s - 1 - y
            x, y = y, x
        x, y = x + s * rx, y + s * ry
        d >>= 2
        s *= 2
    return x, y


cell = {d2xy(2, d): d for d in range(16)}
lines = [f'y = {y} |' + ''.join(f'{cell[(x, y)]:4d}' for x in range(4)) for y in range(3, -1, -1)]
lines.append('      +' + '-' * 16)
lines.append('       ' + ''.join(f' x={x}' for x in range(4)))
print('\n'.join(lines))
