# Noughts and crosses with gates

In [the lab](https://tonyxtyan.github.io/QMKit/demo/gate-noughts/) each of the nine boxes holds a spin. A move is one quantum gate on a box, a CNOT between two, or a measurement, which locks the box for good. Up is a cross and down is a nought. Three locked in a line win.

The state is worked out exactly. What is a choice, and not physics, is the rules, and they were picked by letting computers play each other. The code is [`demos/parts/gate-rules.js`](../demos/parts/gate-rules.js) for the state, the rules and the players, and [`demos/gate-noughts.js`](../demos/gate-noughts.js) for the game.

## The rules

Every spin starts level, along $+x$, $-x$, $+y$ or $-y$ by chance, so that a measurement gives a cross or a nought with even odds. The arrows are shown.

| | Free | Two gates |
|---|---|---|
| Gates on a box | any number | the second one measures and locks it. A CNOT counts for the box that it flips |
| Measuring gates | any number | one for each side |
| Playing straight back | not on the box that the other side has just played on, or for a CNOT the one it flipped. The last open box is an exception | allowed |
| By agreement | a tie, or every box measured at once | |

If all boxes are measured at once, both sides can have a line. The one with more lines wins, and with as many each it is a draw. A win is a point, and a draw half a point each.

## The arrows

You look at the balls from the front, a little from above, so that no two of the six directions look alike.

| Direction | State | On the picture | Colour |
|---|---|---|---|
| $+z$, $-z$ | $`\lvert\uparrow_z\rangle`$, $`\lvert\downarrow_z\rangle`$ | up and down, to the cross and to the nought | none |
| $+x$ | $`\lvert\uparrow_x\rangle = (\lvert\uparrow_z\rangle + \lvert\downarrow_z\rangle)/\sqrt2`$ | short, towards you, with its point in front | pink |
| $-x$ | $`\lvert\downarrow_x\rangle = (\lvert\uparrow_z\rangle - \lvert\downarrow_z\rangle)/\sqrt2`$ | short, away from you, with its back in front | green |
| $+y$ | $`\lvert\uparrow_y\rangle = (\lvert\uparrow_z\rangle + i\lvert\downarrow_z\rangle)/\sqrt2`$ | long, to the right | gold |
| $-y$ | $`\lvert\downarrow_y\rangle = (\lvert\uparrow_z\rangle - i\lvert\downarrow_z\rangle)/\sqrt2`$ | long, to the left | blue |

The colour is the phase between up and down, as in all labs. On the wheel for the colour-blind $+x$ is light, $-x$ dark, $+y$ orange and $-y$ blue. "Names on the balls" writes the states beside the arrows. Where there is room, a large ball beside the board shows the box under the pointer with all six names. The balls are drawn by [`demos/parts/spin-ball.js`](../demos/parts/spin-ball.js).

## The gates

A spin whose arrow points along $x$, $y$ or $z$ is found with certainty to be $+1$ or $-1$ when it is measured along that axis. Every gate here turns such an arrow into another one.

| Gate | What it does to an arrow |
|---|---|
| X, Y, Z | half a turn about that axis |
| √X, √Y, S | a quarter turn about $x$, $y$ or $z$, the way that a right hand's fingers curl |
| √X†, √Y†, S† | the same, the other way |
| H | half a turn about the line between $x$ and $z$, which swaps the two |
| CNOT | flips the second box in the part of the state in which the first is down |

With the first box level and the second up, a CNOT makes a Bell pair:

```math
\frac{|\uparrow\rangle + |\downarrow\rangle}{\sqrt2}\otimes|\uparrow\rangle \;\longrightarrow\; \frac{|\uparrow\uparrow\rangle + |\downarrow\downarrow\rangle}{\sqrt2}.
```

Neither has an arrow of its own then, and a measurement of one tells the other. A second CNOT between them undoes the first.

If the second box lies along $\pm x$, the CNOT leaves it alone, and with $-x$ it turns the arrow of the *first* about $z$ by half a turn. Which box acts on which depends on the arrows.

## The state

Nine spins have 512 amplitudes. These gates never need them. The state is named by nine products of $X$, $Y$ and $Z$, each with a sign, that are certain to be found: at the start $\pm X_1$ or $\pm Y_1$, and so on. A gate $U$ takes each product $P$ to $`U P U^\dagger`$, which is again such a product. This is a stabiliser state, and the bookkeeping is that of Aaronson and Gottesman, *Physical Review A* 70, 052328 (2004).

- **A box is certain** if none of the nine products has an $X$ or a $Y$ in it. The sign of $Z$ then says up or down. Otherwise both answers have the chance ½. No other chances come up for a single box.
- **A box is entangled** if none of $X$, $Y$ and $Z$ on it alone is certain. The entanglement of a set of boxes with the rest, in bits, is the rank of the nine products cut down to that set, less the number of its boxes.
- **A thread** joins two boxes that share information. It has an = where the product $`Z_a Z_b`$ is certainly $+1$, so that both are found alike, and a ≠ where it is $-1$. A dashed one means that neither is certain.
- **All boxes measured** give $2^n$ boards, all as likely, with $n$ from 0 to 9. The lab counts the lines on each of them, and the figure beside the game is that share.

## Why these rules

Two kinds of player met. One is careful: it tries every gate and every answer to it, weighs collapses by their chances, and judges by the chance of a line if all were measured then, with 30% of the weight on what is locked. The other plays as if nothing were quantum: it turns a box to its own mark, locks it with its next move, and plays the ordinary game. It never uses a CNOT. In all games below the careful one makes one move in ten anyhow.

| | Free | Two gates |
|---|---|---|
| Not quantum against careful: wins, losses | 52% to 37%, 756 games | 22% to 78%, 731 games |
| Careful against one that makes four moves in ten anyhow | 75% to 17%, 127 games | 62% to 35%, 182 games |
| Moves in those games | 20 | 13 |
| Who starts wins, and who does not, in those games | 54% to 37% | 37% to 59% |

- **On the free level the ordinary game is enough.** Any lone box can be turned to one side for certain by one gate, measuring costs only a move, and nobody can turn the box back at once. So the level is a good place to learn the gates.
- **On the level of two gates it is not.** A box with one gate on it can be turned over by the other side, which closes it. So one tries not to be the first on a box, or entangles it: a box without an arrow cannot be turned to one side by any gate on it alone.
- **Playing straight back** is left out of the free level because careful players then undo each other without end. You can allow it among the advanced settings, and agree on a tie, as in chess.
- **Who starts** matters on both levels, so the two sides take turns at it.

These are computers that look two moves ahead, not perfect players and not people. The figures in the first row are good to about 2 points, and the others to about 4.

## How it was checked

[`tests/js/demos/gate-noughts.test.mjs`](../tests/js/demos/gate-noughts.test.mjs) plays random games in two ways, with the nine products and with all 512 amplitudes and plain matrices, and compares every arrow, every chance, every link between two boxes and the entanglement after every move.

Allan Goff's game, in which a mark sits in two squares at once, is [a lab of its own](https://tonyxtyan.github.io/QMKit/demo/noughts/). [Qubit Tic Tac Toe](https://github.com/honlin96/Qubit-Tic-Tac-Toe), from a Qiskit hackathon in Singapore in 2019, has gates and measurements on nine qubits too, all of which start at zero.
