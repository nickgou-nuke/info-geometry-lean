"""Draw exact coordinate relationships used in the theorem contract.

This illustration is not proof evidence. The squared-distance encoding is
p = |z|^2 / (|z|^2 + |1-z|^2), eta = log(|z|/|1-z|).
"""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> None:
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 10,
        "axes.titlesize": 12, "axes.titleweight": "bold",
        "axes.spines.top": False, "axes.spines.right": False,
        "svg.fonttype": "none",
    })
    fig, axes = plt.subplots(2, 2, figsize=(12, 9.5))
    fig.subplots_adjust(left=.075, right=.97, bottom=.105, top=.88,
                        hspace=.45, wspace=.28)
    fig.suptitle("Apollonius ratios, Aitchison coordinates, Peirce action",
                 fontsize=17, fontweight="bold", y=.97)
    fig.text(.5, .925,
             r"Squared-distance encoding: $p=|z|^2/(|z|^2+|1-z|^2)$, "
             r"$\eta=\log(|z|/|1-z|)=\frac{1}{2}\log(p/(1-p))$",
             ha="center", fontsize=12)
    samples = np.array([-1., -.5, 0., .5, 1.])
    colors = [plt.get_cmap("coolwarm")((s + 1) / 2) for s in samples]

    ax = axes[0, 0]
    theta = np.linspace(0, 2 * np.pi, 700)
    for eta, color in zip(samples, colors):
        ratio = np.exp(eta)
        if eta == 0:
            ax.axvline(.5, color=color, lw=2, label=rf"$\eta={eta:g}$")
        else:
            center = ratio**2 / (ratio**2 - 1)
            radius = ratio / abs(1 - ratio**2)
            ax.plot(center + radius * np.cos(theta), radius * np.sin(theta),
                    color=color, lw=2, label=rf"$\eta={eta:g}$")
    ax.scatter([0, 1], [0, 0], color="#152236", zorder=5, s=35)
    ax.annotate("focus 0", (0, 0), xytext=(-10, -20), textcoords="offset points")
    ax.annotate("focus 1", (1, 0), xytext=(-10, -20), textcoords="offset points")
    ax.set(xlim=(-1.8, 2.8), ylim=(-1.65, 1.65), xlabel="Re z", ylabel="Im z")
    ax.set_aspect("equal", adjustable="box")
    ax.set_title("A. Each ratio circle is one composition", pad=12)
    ax.legend(loc="upper center", ncol=5, fontsize=8, frameon=False,
              bbox_to_anchor=(.5, 1.02), handlelength=1)
    ax.grid(alpha=.15)

    ax = axes[0, 1]
    eta_line = np.linspace(-1.5, 1.5, 300)
    ax.plot(eta_line, -eta_line, color="#98a5b5", lw=1.5)
    for eta, color in zip(samples, colors):
        p = (1 + np.tanh(eta)) / 2
        ax.scatter([eta], [-eta], color=color, edgecolor="white", s=80, zorder=4)
        ax.annotate(rf"$p={p:.3f}$", (eta, -eta), xytext=(12, 9),
                    textcoords="offset points", fontsize=9)
    ax.axhline(0, color="#b9c3cf", lw=.7)
    ax.axvline(0, color="#b9c3cf", lw=.7)
    ax.set(xlim=(-1.6, 1.9), ylim=(-1.6, 1.6),
           xlabel=r"$\mathrm{clr}_1=\eta$", ylabel=r"$\mathrm{clr}_2=-\eta$")
    ax.set_aspect("equal", adjustable="box")
    ax.set_title("B. The same colors become a straight CLR line", pad=12)
    ax.text(.04, .05, r"$d_A^2=2(\Delta\eta)^2$", transform=ax.transAxes,
            fontsize=12, bbox={"facecolor": "white", "edgecolor": "none", "alpha": .9})
    ax.grid(alpha=.15)

    ax = axes[1, 0]
    eta_line = np.linspace(-2.5, 2.5, 600)
    ax.plot(eta_line, np.full_like(eta_line, 4), "--", color="#7057a3",
            lw=2, label="Interval Hilbert: 4")
    ax.plot(eta_line, np.full_like(eta_line, 2), color="#277e8e",
            lw=2.5, label="Aitchison: 2")
    ax.plot(eta_line, 1 / np.cosh(eta_line)**2, color="#b96b20",
            lw=2.5, label=r"Fisher: $\mathrm{sech}^2\eta$")
    ax.set(xlim=(-2.5, 2.5), ylim=(0, 4.5), xlabel=r"Rapidity $\eta$",
           ylabel=r"Coefficient of $d\eta^2$")
    ax.set_title("C. Shared coordinate, distinct metric lengths", pad=12)
    ax.legend(loc="upper right", bbox_to_anchor=(1, .86), frameon=False, fontsize=9)
    ax.grid(alpha=.15)

    ax = axes[1, 1]
    eta_line = np.linspace(-1, 1, 600)
    u, v = np.exp(2 * eta_line), np.exp(-2 * eta_line)
    x, t = (u + v) / np.sqrt(2), (u - v) / np.sqrt(2)
    ax.plot(x, t, color="#34485e", lw=1.8)
    for eta, color in zip(samples, colors):
        u, v = np.exp(2 * eta), np.exp(-2 * eta)
        ax.scatter([(u + v) / np.sqrt(2)], [(u - v) / np.sqrt(2)],
                   color=color, edgecolor="white", s=80, zorder=4)
    null_x = np.linspace(0, 5.7, 100)
    ax.plot(null_x, null_x, "--", color="#c6cdd6", lw=.8)
    ax.plot(null_x, -null_x, "--", color="#c6cdd6", lw=.8)
    ax.set(xlim=(0, 5.8), ylim=(-5.8, 5.8),
           xlabel=r"$x=(u+v)/\sqrt{2}$", ylabel=r"$t=(u-v)/\sqrt{2}$")
    ax.set_title("D. Conjugation preserves the neutral quadratic form", pad=12)
    ax.text(.04, .88, r"$(u,v)\mapsto(e^{2\eta}u,e^{-2\eta}v)$",
            transform=ax.transAxes, fontsize=10)
    ax.text(.04, .77, r"$x^2-t^2=2uv=2$", transform=ax.transAxes, fontsize=12)
    ax.grid(alpha=.15)

    fig.text(.5, .025,
             "Colors carry the same parameter across panels. The planar observation collapses circles; "
             "the Peirce action operates on a separate tangent carrier.",
             ha="center", fontsize=9, color="#4c5c6e")
    destination = Path(__file__).parent
    fig.savefig(destination / "apollonius-aitchison-peirce.png", dpi=180, facecolor="white")
    fig.savefig(destination / "apollonius-aitchison-peirce.svg", facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    main()
