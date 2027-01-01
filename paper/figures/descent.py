"""Simulated noise part V at p/n near 4 in dimensions one, two and three."""
import itertools
import json
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import matplotlib  # noqa: E402

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

DATA = Path(__file__).with_name('descent.json')
SIZES = {1: [(40, 200), (80, 200), (160, 200), (320, 200), (640, 200)],
         2: [(4, 200), (8, 200), (12, 100), (16, 60), (22, 24)],
         3: [(2, 200), (3, 100), (4, 40), (5, 16)]}


def one(job):
    dim, size, draw = job
    waves = np.array(
        list(itertools.product(range(-size, size + 1), repeat=dim)), float)
    nodes = len(waves) // 4
    rng = np.random.default_rng([dim, size, draw])
    phase = rng.random((nodes, dim)) @ waves.T
    s = np.linalg.svd(np.exp(2j * np.pi * phase), compute_uv=False)
    return dim, nodes, float(np.sum(s**-2))


def simulate():
    jobs = [(dim, size, i) for dim, rows in SIZES.items()
            for size, draws in rows for i in range(draws)]
    with ProcessPoolExecutor(4) as pool:
        runs = list(pool.map(one, jobs, chunksize=4))
    out = {}
    for dim, nodes, value in runs:
        out.setdefault(str(dim), {}).setdefault(str(nodes), []).append(value)
    return {dim: [[int(n), *np.percentile(v, [25, 50, 75]).round(4), len(v)]
                  for n, v in rows.items()] for dim, rows in out.items()}


if __name__ == '__main__':
    if not DATA.exists():
        DATA.write_text(json.dumps(simulate(), indent=1) + '\n')
    data = json.loads(DATA.read_text())
    plt.rcParams.update({'font.size': 12, 'mathtext.fontset': 'cm',
                         'pdf.fonttype': 42})
    fig, axes = plt.subplots(1, 3, figsize=(11, 3.2))
    looks = {'1': ('#9E4110', '$d=1$: a power of $n$ above one'),
             '2': ('#22487D', r'$d=2$: like $\log n$'),
             '3': ('#006962', '$d=3$: a finite limit')}
    for ax, (dim, (color, title)) in zip(axes, looks.items()):
        n, low, mid, high, _ = np.array(data[dim]).T
        ax.fill_between(n, low, high, color=color, alpha=.16, lw=0)
        ax.plot(n, mid, 'o-', color=color, lw=2, ms=5)
        ax.set_title(title, color=color, fontsize=13)
        ax.set_xscale('log')
        ax.set_xticks(n, [str(int(t)) for t in n])
        ax.minorticks_off()
        ax.set_xlabel('nodes $n$')
        ax.spines[['top', 'right']].set_visible(False)
        ax.grid(axis='y', color='#dddddd', lw=.6)
        ax.set_axisbelow(True)
    axes[0].set_yscale('log')
    axes[0].set_ylabel('noise part $V$')
    axes[1].set_ylim(0, 1.7)
    axes[2].set_ylim(0, .6)
    axes[2].axhline(1 / 3, color='#555555', lw=1, ls=(0, (4, 3)))
    axes[2].text(31, .29, r'lower bound of the limit at $\gamma=4$: 1/3',
                 color='#555555', fontsize=10.5, va='top')
    fig.tight_layout(pad=.4, w_pad=1.6, rect=(0, .145, 1, 1))
    counts = {dim: list(dict.fromkeys(row[4] for row in data[dim]))
              if len({row[4] for row in data[dim]}) == 1
              else [row[4] for row in data[dim]] for dim in looks}
    draws = '; '.join(f'{", ".join(map(str, rows))} for $d={dim}$'
                      for dim, rows in counts.items())
    fig.text(.5, .075, r'Simulated $V$ for the cubes $[-1,1]^d$ at $\gamma=4$ '
             r'($n=\lfloor p/4\rfloor$). Dots: medians. Bands: lower to upper '
             r'quartile. Dashed: $1/(\gamma-1)=1/3$.',
             ha='center', fontsize=11.5, color='#222222')
    fig.text(.5, .012, f'Draws per point: {draws}. '
             r'Titles: the proved laws for $n\to\infty$.',
             ha='center', fontsize=11.5, color='#222222')
    fig.savefig(Path(__file__).with_suffix('.pdf'),
                metadata={'CreationDate': None})
