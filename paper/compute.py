"""Recompute the exponents quoted in the paper and quote the simulation.

The simulated values of V are written by figures/descent.py to
figures/descent.json. This file reads the medians from there.
"""

import json
import math
from fractions import Fraction

from ouropen_emit import Emitter


def euler_sum(term, count=60):
    """Alternating sum of term(k) by repeated averaging of partial sums."""
    total, sums = 0.0, []
    for k in range(count):
        total += (-1)**k * term(k)
        sums.append(total)
    while len(sums) > 1:
        sums = [(a + b) / 2 for a, b in zip(sums, sums[1:])]
    return sums[0]


def slope_integral(theta):
    """Integral of exp(theta u)/cosh(u) over u > 0, by expanding 1/cosh."""
    return euler_sum(lambda k: 2 / (2 * k + 1 - theta))


def exponent(gamma):
    low, high = 0.0, 1.0 - 1e-15
    for _ in range(80):
        middle = (low + high) / 2
        if slope_integral(middle) < math.pi * gamma / 2:
            low = middle
        else:
            high = middle
    return 2 / low - 1


if __name__ == '__main__':
    output = Emitter()
    catalan = euler_sum(lambda k: 1 / (2 * k + 1)**2)
    output.check('value_at_zero',
                 abs(slope_integral(0) - math.pi / 2) < 1e-12)
    output.check(
        'limit_near_one',
        abs(1e-4 * exponent(1.0001) - 8 * catalan / math.pi) < 1e-3)
    output.check('limit_at_infinity',
                 abs(1e4 * (exponent(1e4) - 1) - 8 / math.pi) < 1e-2)
    for key, gamma in [('a', 1.5), ('b', 2), ('c', 3), ('d', 4), ('e', 10)]:
        output.emit('tau_' + key, f'{exponent(gamma):.3f}',
                    note=f'Exponent at ratio {gamma}')
    with open('figures/descent.json') as handle:
        data = json.load(handle)
    draws = {'one': data['1'][-1], 'three_a': data['3'][0],
             'three_b': data['3'][-1]}
    for key, row in draws.items():
        output.emit('draws_' + key, row[4], note='Draws of the nodes')
    nodes, low, median, high, _ = data['1'][-1]
    output.emit('n_one', nodes, note='Nodes, dimension one')
    output.emit('ratio_one', f'{math.log(median) / math.log(nodes):.2f}',
                note='log of the median of V over log n, dimension one')
    for key, value in [('low', low), ('med', median), ('high', high)]:
        output.emit(key + '_one', f'{value:.0f}',
                    note='Quartile of V, dimension one')
    for key, row in [('a', data['2'][1]), ('b', data['2'][-1])]:
        output.emit('n_two_' + key, row[0], note='Nodes, dimension two')
        output.emit('med_two_' + key, f'{row[2]:.2f}',
                    note='Median of V, dimension two')
    for key, row in [('a', data['3'][0]), ('b', data['3'][-1])]:
        output.emit('low_three_' + key, f'{row[1]:.2f}',
                    note='Lower quartile of V, dimension three')
        output.emit('high_three_' + key, f'{row[3]:.2f}',
                    note='Upper quartile of V, dimension three')
        output.emit('n_three_' + key, row[0], note='Nodes, dimension three')
        output.emit('med_three_' + key, f'{row[2]:.2f}',
                    note='Median of V, dimension three')
        output.check('above_bound_' + key,
                     Fraction(str(row[2])) > Fraction(1, 3))
    output.save()
