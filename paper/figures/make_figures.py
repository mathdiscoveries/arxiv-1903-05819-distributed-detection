"""Generate 300-DPI figures for arxiv-1903-05819-distributed-detection.

Outputs inside this directory:
  - hero_distributed_detection.png (four rare outputs and allocation bounds)
  - exponent_landscape.png (2-panel numerical evaluation of the exponent)

The numerical panels use the bracketing routine of compute.py in the parent
directory. The script fails if the largest grid value is not attained in the
interior of the square, because the caption says so.
"""

from __future__ import annotations

# Standard Library
import math
from pathlib import Path
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as patches
import matplotlib.pyplot as plt
import numpy as np


OUTDIR = Path(__file__).resolve().parent
sys.path.insert(0, str(OUTDIR.parent))

# First Party
from compute import CORNERS, Exponent


BLUE = '#2563A8'
BLUE_LIGHT = '#DBEAFE'
AMBER = '#D97706'
AMBER_LIGHT = '#FEF3C7'
CRIMSON = '#BE123C'
CRIMSON_LIGHT = '#FFE4E6'
INK = '#1B365D'
SLATE = '#475569'
BORDER = '#CBD5E1'

GRID = 25
ROWS = (2.1, 1.3, 0.5)

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'axes.edgecolor': BORDER,
    'axes.labelcolor': INK,
    'text.color': INK,
    'xtick.color': SLATE,
    'ytick.color': SLATE,
})


def hero() -> None:
    """Draw the four exceptional observations beside the allocation square."""
    fig = plt.figure(figsize=(7.0, 1.98), facecolor='#F5F8FB')
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, 7), ylim=(0, 1.98))
    ax.axis('off')
    teal, rust = '#00746D', '#B74024'

    def label(x, y, text, color=INK, bold=False, align='left', size=9):
        ax.text(x, y, text, size=size, color=color, va='center', ha=align,
                weight='bold' if bold else 'normal')

    label(.12, 1.78, 'Each row detects one input', bold=True, size=10)
    label(.12, 1.47, 'Sequence', SLATE)
    label(1.03, 1.47, 'Map', SLATE)
    label(1.58, 1.47, 'Rare output', SLATE)
    label(2.85, 1.47, 'Input', SLATE)
    for i, (z, x) in enumerate(((2, 3), (1, 1), (1, 2), (0, 0))):
        y = 1.17 - .285 * i
        color = BLUE if i < 2 else teal
        label(.12, y, 'Test' if i < 2 else 'Training', color, True)
        label(1.24, y, ('W₀', 'W₁')[i % 2], color, True, 'center')
        label(2.09, y, str(z), color, True, 'center')
        ax.annotate('', (2.29, y), (2.84, y),
                    arrowprops=dict(arrowstyle='->', color=color, lw=1.1))
        ax.add_patch(patches.Circle((3.08, y), .121, color=color))
        label(3.08, y, str(x), 'white', True, 'center')
    ax.plot([3.46] * 2, [.15, 1.81], color=BORDER, lw=.8)
    label(3.66, 1.78, 'Every optimum is interior', bold=True, size=10)
    x, y, side = 3.95, .39, 1.06
    ax.add_patch(patches.Rectangle((x, y), side, side, facecolor='white',
                                   edgecolor=rust, lw=2.5))
    ax.plot(x + side / 2, y + side / 2, 'o', ms=8, color=teal)
    label(4.48, .17, 'Test share', SLATE, align='center', size=8.5)
    ax.text(3.73, .92, 'Training share', color=SLATE, size=8.5,
            rotation=90, ha='center', va='center')
    label(5.26, 1.36, 'Half splits', teal, True)
    label(5.26, 1.07, 'above 1.6895', teal)
    label(5.26, .68, 'All four edges', rust, True)
    label(5.26, .39, 'below 1.4', rust)
    fig.savefig(OUTDIR / 'hero_distributed_detection.png', dpi=400)
    plt.close(fig)


def landscape() -> None:
    lam = 1 / 64
    model = Exponent(1e-4, 1.0, lam)
    axis = np.linspace(0.0, 1.0, GRID)
    grid = np.array([[model.bracket(float(a), float(b))[0] for a in axis]
                     for b in axis])
    row, col = np.unravel_index(int(grid.argmax()), grid.shape)
    if {row, col} & {0, GRID - 1}:
        raise ValueError(f'grid maximum at a_0={axis[col]}, b_0={axis[row]}')
    print(f'grid maximum {grid.max():.4f} at a_0={axis[col]:.4f}, '
          f'b_0={axis[row]:.4f}')

    fig, (left, right) = plt.subplots(
        1, 2, figsize=(11.4, 4.3), gridspec_kw=dict(width_ratios=(1.06, 1)))
    shade = left.contourf(axis, axis, grid, levels=np.linspace(0, 2.0, 21),
                          cmap='Blues')
    bar = fig.colorbar(shade, ax=left, pad=0.06, ticks=np.arange(0, 2.1, 0.4))
    bar.set_label('exponent', fontsize=10)
    bar.outline.set_edgecolor(BORDER)
    corner = {(a, b): max(model.bracket(a, b)[0], 0.0) for a, b in CORNERS}
    plate = dict(boxstyle='round,pad=0.18', facecolor='white',
                 edgecolor='none', alpha=0.9)
    for (a, b), value in corner.items():
        left.plot(a, b, 'o', ms=9, mfc='white', mec=INK, mew=1.6,
                  clip_on=False, zorder=5)
        left.annotate(f'{value:.2f}', (a, b), textcoords='offset points',
                      xytext=(-12 if a else 12, -13 if b else 13),
                      ha='right' if a else 'left', va='center', fontsize=10,
                      bbox=plate)
    left.plot(axis[col], axis[row], '*', ms=17, mfc=CRIMSON, mec='white',
              mew=1.0, clip_on=False, zorder=6)
    left.annotate(f'grid maximum {grid.max():.2f}', (axis[col], axis[row]),
                  textcoords='offset points', xytext=(-14, 0), ha='right',
                  va='center', fontsize=10, bbox=plate)
    pair = model.bracket(1.0, 0.5)[0]
    left.plot(1.0, 0.5, 'o', ms=9, mfc=AMBER, mec='white', mew=1.2,
              clip_on=False, zorder=6)
    left.annotate(rf"$(a',b')$: {pair:.2f}", (1.0, 0.5),
                  textcoords='offset points', xytext=(-12, 0),
                  ha='right', va='center', fontsize=10,
                  bbox=plate)
    left.set_xlabel(r'$a_0$: share of the test sequence sent through $W_0$')
    left.set_ylabel(r'$b_0$: share of the training data through $W_0$')
    left.set_title(r'(A) Exponent at $\varepsilon=10^{-4}$', fontsize=11.5,
                   fontweight='bold', loc='left', pad=12)
    left.set_aspect('equal')
    left.tick_params(pad=8)

    decades = np.arange(2.0, 6.01, 0.5)
    best, mixed = [], []
    for power in decades:
        at = Exponent(10.0 ** -power, 1.0, lam)
        best.append(max(at.bracket(*pair)[0] for pair in CORNERS))
        mixed.append(at.bracket(1.0, 0.5)[0])
    right.axhline(2 * math.log(2), color=SLATE, lw=1.2, ls=(0, (5, 4)))
    right.text(2.02, 2 * math.log(2) + 0.05, r'corner bound $2\,\log 2$',
               fontsize=9.6, color=SLATE, va='bottom',
               bbox=dict(boxstyle='square,pad=0.1', facecolor='white',
                         edgecolor='none'))
    right.plot(decades, mixed, color=AMBER, lw=2.1, marker='o', ms=6.8,
               mec='white', mew=1.2, label=r"mixed pair $(a',b')$")
    right.plot(decades, best, color=BLUE, lw=2.1, marker='D', ms=5.8,
               mec='white', mew=1.2, label='best deterministic pair')
    right.legend(loc='upper left', frameon=True, facecolor='white',
                 edgecolor='none', framealpha=0.95, fontsize=9.8,
                 handlelength=2.2, bbox_to_anchor=(0.01, 0.99))
    right.set_xlim(1.85, 6.15)
    right.set_ylim(0, 2.8)
    right.set_xlabel(r'$\log_{10}(1/\varepsilon)$')
    right.set_ylabel('exponent')
    right.set_title(r'(B) Values as $\varepsilon$ decreases', fontsize=11.5,
                    fontweight='bold', loc='left', pad=12)
    right.grid(axis='y', color='#E2E8F0', lw=0.8)
    right.set_axisbelow(True)
    for side in ('top', 'right'):
        right.spines[side].set_visible(False)
    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUTDIR / 'exponent_landscape.png', dpi=300)
    plt.close(fig)


if __name__ == '__main__':
    hero()
    landscape()
