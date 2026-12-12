# The Pythagorean theorem in Lean 4, explained for humans

This repository contains a complete Lean 4 proof of the Pythagorean
theorem, plus a plain-English explanation of the proof and of Lean itself.
The proof is in one file, [`Pythagorean.lean`](Pythagorean.lean), and it
needs no imports and no library downloads.

## The statement

In high-school notation the theorem says: if a right triangle has legs of
length `a` and `b` and hypotenuse of length `c`, then

```text
a^2 + b^2 = c^2.
```

The Lean file proves it in two equivalent forms.

1. **Vector form** (`Vec.pythagorean_vectors`): if two plane vectors `u`
   and `v` are perpendicular, then the squared length of `u + v` equals
   the squared length of `u` plus the squared length of `v`.
2. **Triangle form** (`Vec.pythagorean_triangle`): if points `p`, `q`,
   `r` form a right angle at `p`, then the squared distance from `q` to
   `r` (the hypotenuse) equals the squared distance from `p` to `q` plus
   the squared distance from `p` to `r` (the two legs).

Two design choices are worth stating up front.

- **Squared lengths, not lengths.** The file defines `normSq u`, the
  squared length of a vector, and `distSq p q`, the squared distance
  between two points. The theorem is really about squares, so working
  with squares avoids square roots completely.
- **Rational coordinates.** Coordinates have type `Rat`, the rational
  numbers, instead of the real numbers. Every step of the proof is a
  polynomial identity, and those identities hold over the rationals
  exactly as they do over the reals. Using `Rat` keeps the proof
  self-contained: no Mathlib import, no large download, and exact
  arithmetic with no rounding. Rational points are dense in the real
  plane, so this is the same geometry, checked with exact fractions.

## How to check it

- Lean version: **Lean 4.36.0** (pinned in `lean-toolchain` as
  `leanprover/lean4:v4.36.0`).
- Mathlib version: **not used**. The proof depends only on Lean itself.
  Mathlib is Lean's big community mathematics library; this proof is
  deliberately written so that it does not need it.

With Lean installed (for example through
[elan](https://github.com/leanprover/elan), Lean's toolchain manager),
either of these commands checks the whole proof:

```bash
lean Pythagorean.lean
```

or, using Lake, Lean's build tool:

```bash
lake build
```

Both finish in a few seconds. The only output is two lines like:

```text
'Vec.pythagorean_vectors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vec.pythagorean_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those three names are Lean's standard built-in axioms, which ship with
Lean itself and are pulled in by the `grind` tactic used for the algebra
steps. What matters is what is **not** in the list: there is no `sorryAx`.
A `sorry` in Lean means "trust me, proof to come", and any theorem proved
with one depends on the extra axiom `sorryAx`. Its absence is machine
checked evidence that there is no `sorry` hiding anywhere in the proof,
and the file declares no new axioms of its own. You can also grep the file:
the only occurrences of the word "sorry" are in comments explaining this.

## Walkthrough: how the proof works

The proof follows the coordinate geometry you already know. Put the right
angle at the origin, describe the two legs as vectors, and expand a
square. The one extra term that appears is exactly the thing a right
angle makes vanish.

### Setting up vectors (`Vec`, `dot`, `normSq`, `Perpendicular`)

A vector is just a pair of coordinates:

```lean
structure Vec where
  x : Rat
  y : Rat
```

Addition and subtraction are coordinate by coordinate, so `u + v` and
`u - v` mean what you expect. Two definitions do all the geometric work:

```lean
def dot (u v : Vec) : Rat :=
  u.x * v.x + u.y * v.y

def normSq (u : Vec) : Rat :=
  u.x ^ 2 + u.y ^ 2
```

`dot u v` is the dot product. `normSq u` is the squared length: if `u`
has coordinates `(x, y)`, its length is the square root of `x^2 + y^2`,
so its squared length is `x^2 + y^2`.

Perpendicular is defined through the dot product:

```lean
def Perpendicular (u v : Vec) : Prop :=
  dot u v = 0
```

Why is this the right definition of a right angle? For nonzero vectors
the dot product also equals `|u| * |v| * cos θ`, where `θ` is the angle
between them. That product is zero exactly when `cos θ = 0`, which is
exactly when `θ` is a right angle. (The zero vector also has dot product
zero with everything. It has no direction and no angle, but the theorem
is still true for it, so this harmless convention costs nothing.)

### Step 1: expand the square (`normSq_add_expand`)

The first lemma is pure algebra, true for any two vectors, right angle
or not:

```lean
theorem normSq_add_expand (u v : Vec) :
    normSq (u + v) = normSq u + normSq v + 2 * dot u v
```

In ordinary notation: `|u + v|^2 = |u|^2 + |v|^2 + 2 (u · v)`. You can
see why by writing `u = (x1, y1)` and `v = (x2, y2)` and expanding
`(x1 + x2)^2 + (y1 + y2)^2`. The pure `x1, y1` terms give `|u|^2`, the
pure `x2, y2` terms give `|v|^2`, and the mixed terms collect into
`2 (x1 x2 + y1 y2)`, which is `2 (u · v)`. That mixed part is called the
cross term.

In the Lean proof, a `show` line rewrites the goal into exactly that
coordinate equation, and then one tactic, `grind`, finishes it. `grind`
is a general purpose automation tactic built into Lean: here it expands
both sides of the equation and checks that the terms match. It is doing
the same expand-and-collect work you would do by hand, just without
arithmetic slips, and Lean's kernel rechecks its work afterwards (more
on the kernel below).

### Step 2: the right angle kills the cross term (`pythagorean_vectors`)

Now add the hypothesis `h : Perpendicular u v`, which by definition
means `dot u v = 0`. The proof is a three line calculation, written in
Lean with `calc`, which chains equalities one step at a time:

```lean
calc
  normSq (u + v) = normSq u + normSq v + 2 * dot u v :=
    normSq_add_expand u v
  _ = normSq u + normSq v + 2 * 0 := by
    rw [h]
  _ = normSq u + normSq v := by
    grind
```

Read it as a sentence. First, expand the square (step 1). Second,
replace `dot u v` by `0`, which is what `rw [h]` does: it rewrites using
the hypothesis `h`. Third, `2 * 0` contributes nothing, so what remains
is `normSq u + normSq v`. That is the Pythagorean theorem: the squared
length of the hypotenuse vector `u + v` is the sum of the squared
lengths of the legs. The entire geometric content of the theorem is
that one substitution: a right angle is precisely the condition that
makes the cross term zero.

### Step 3: from vectors to a triangle (`pythagorean_triangle`)

The triangle form says the same thing with points instead of vectors.
The legs are the vectors `q - p` and `r - p` (from the right-angle
corner `p` to the other two corners), and the hypotenuse is the vector
`r - q`. One small identity connects them:

```text
(r - p) - (q - p) = r - q
```

The `p` cancels: going from `q` to `r` is the same displacement as
going from `p` to `r` minus going from `p` to `q`. In Lean this is the
`have hvec` step, proved coordinate by coordinate.

Because the hypotenuse is a difference of leg vectors rather than a
sum, the proof uses the companion expansion `normSq_sub_expand`:

```text
|u - v|^2 = |u|^2 + |v|^2 - 2 (u · v)
```

The sign of the cross term flips, but that does not matter: the dot
product is still zero by the right-angle hypothesis, so the cross term
still vanishes, and the same three step calculation gives
`distSq q r = distSq p q + distSq p r`.

### Sanity checks

The file ends with two concrete checks. `normSq_mk` confirms the
classical shape: a vector with components `a` and `b` has squared length
`a^2 + b^2`. And an `example` runs the familiar 3-4-5 triangle through
the triangle theorem: legs from `(0, 0)` to `(3, 0)` and `(0, 4)`,
hypotenuse from `(3, 0)` to `(0, 4)`, squared lengths `9 + 16 = 25`.
Lean checks this instance with no extra work, because the general
theorem already covers it.

## Lean for beginners

### What a proof assistant is

A proof assistant is software that checks mathematical proofs the way a
compiler checks programs. You write definitions, state theorems, and
give proofs in a formal language. The assistant verifies every step. If
a step is wrong, vague, or missing, it refuses to accept the proof.
There is no "the reader can fill in the details": either the proof is
complete and correct, or it does not compile.

This is stricter than ordinary mathematical writing, and that is the
point. A human referee can miss a subtle gap. A proof assistant cannot
be talked into accepting one.

### Types and propositions

Lean is built on type theory. Every expression has a type, written with
a colon: `u : Vec` says `u` is a vector, and `3 : Rat` says `3` is a
rational number. Types prevent nonsense early: you cannot add a vector
to a number, because the types do not line up.

The key idea is that propositions are types too. A statement like
`normSq (u + v) = normSq u + normSq v` is a type, and a proof of that
statement is a term (a value) of that type. So "proving a theorem" and
"writing a program with a given type" are the same activity. When the
file says

```lean
theorem pythagorean_vectors (u v : Vec) (h : Perpendicular u v) :
    normSq (u + v) = normSq u + normSq v := by
  ...
```

it is declaring a function that takes two vectors and a proof `h` that
they are perpendicular, and produces a proof of the equation. The
hypothesis `h` is an input, just like `u` and `v`. That is why the proof
can use `rw [h]`: `h` is data the proof was handed.

Definitions like `Perpendicular` return `Prop`, the type of
propositions. `Perpendicular u v` unfolds to `dot u v = 0`, and Lean
knows the two are the same thing, which is why `h` can be used where an
equation is needed.

### Tactics

Most Lean proofs are written with tactics: commands that transform the
goal step by step. The goal is what remains to be proved; each tactic
either simplifies it, splits it, or closes it. Tactics used in this
file:

- `show` restates the goal in an equivalent form (here, unfolding
  definitions into coordinates) so the next step is clearer.
- `rw [h]` rewrites the goal using an equation `h`, replacing its left
  side with its right side.
- `calc` chains a sequence of equalities, each with its own
  justification, like a hand written calculation.
- `obtain` and `congr` break vectors into coordinates and reduce a
  vector equality to coordinate equalities.
- `grind` is built-in automation: it searches for a proof of goals like
  polynomial identities, so the human does not have to spell out every
  rearrangement of terms.

Tactics are not trusted. They are programs that build a proof term, and
if they build something wrong, the next stage rejects it.

### The kernel

The kernel is the small, trusted core of Lean. After tactics finish, the
kernel independently checks the final proof term against the stated
theorem, using only the basic rules of the logic. Tactics, libraries,
and user code can all be buggy; the kernel is the part that must be
right, so it is kept deliberately small and simple.

This is what makes the `#print axioms` output at the end of the file
meaningful. The kernel tracks exactly which axioms each proof depends
on. Lean ships with three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) that ordinary mathematics uses freely.
If a proof used `sorry`, the kernel would report the extra axiom
`sorryAx`, and everyone would know the proof has a hole. Here it does
not, so the proof is complete.

### What Mathlib is

Mathlib is the large community library of mathematics formalized in
Lean: algebra, analysis, geometry, number theory, topology, and much
more, all machine checked. It contains, among many other things, a
fully general theory of inner product spaces, where the Pythagorean
theorem appears in abstract form. This entry does not import Mathlib,
for two reasons: the coordinate proof is short enough to stand on its
own, and a file with no dependencies can be checked by anyone in
seconds, with no multi-gigabyte library download. The trade-off is the
coordinate type: Mathlib would give real numbers and abstract vector
spaces, while this file uses rational coordinates in the plane. The
proof idea, expand the square and watch the cross term vanish, is the
same one Mathlib's general version rests on.

## Where Lean is used beyond this

- **Research mathematics.** Large formalization projects use Lean to
  check hard results with certainty. Examples include the Liquid Tensor
  Experiment, which verified a key theorem from condensed mathematics
  that even its author found hard to be sure about, and the ongoing
  project to formalize the proof of Fermat's Last Theorem. Mathlib
  itself is now a substantial fraction of undergraduate and graduate
  mathematics, checked line by line.
- **Verifying software.** Because a Lean proof is a program the kernel
  checks, Lean is used to prove that software does what it claims. A
  public example is AWS's Cedar authorization language, whose core
  semantics and security properties were modelled and proved in Lean.
  Similar work verifies compilers, cryptographic implementations, and
  protocol designs, where a single bug can be expensive or dangerous
  and "we tested it a lot" is not enough.
- **Cryptography and hardware.** Formal methods, including Lean based
  ones, are used to verify cryptographic code and hardware designs
  against their specifications. The pattern is the same as in this
  file, scaled up: state precisely what "correct" means, then let the
  kernel check the proof.
- **AI theorem proving.** Lean's machine checkable proofs make it a
  natural target for AI systems: an AI can propose a proof, and Lean
  gives a definite yes or no. DeepMind's AlphaProof, which reached
  silver medal level at the 2024 International Mathematical Olympiad,
  worked by searching for Lean proofs of formalized problems.
- **Teaching.** Lean is used in university courses to teach proof
  writing, because the feedback is immediate and exact: a gap in an
  argument is flagged at the line where it happens, instead of days
  later in marking. Small files like this one, where the whole proof
  fits on a screen and checks in seconds, are a common first taste.

## Files

- `Pythagorean.lean`: the proof, with comments.
- `lean-toolchain`: pins Lean 4.36.0.
- `lakefile.toml`: lets `lake build` check the proof.
- `README.md`: this explanation.
