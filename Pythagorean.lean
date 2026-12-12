/-!
# The Pythagorean theorem in Lean 4

This file proves the Pythagorean theorem for vectors in the plane, and then
restates it for a right triangle given by three points.

Coordinates are rational numbers (`Rat`). That choice keeps the file
self-contained: it needs no imports and no Mathlib download, so anyone with
Lean 4 can check it in seconds. The algebra is exactly the algebra you would
use over the real numbers. Rational coordinates are dense in the real plane,
and every step below is a polynomial identity, so nothing about the proof
idea depends on the coordinate type being `Rat` rather than the reals.

Lengths are handled through squared lengths. That avoids square roots
entirely, which is both simpler and closer to the classical statement
`a ^ 2 + b ^ 2 = c ^ 2`: the theorem is really a statement about squares.

Checked with Lean 4.36.0. Mathlib is not used.
Check it with: `lean Pythagorean.lean` (or `lake build` in this repo).
-/

/-- A vector (or point) in the plane, given by its two coordinates. -/
structure Vec where
  x : Rat
  y : Rat
deriving DecidableEq, Repr

namespace Vec

/-- Add two vectors coordinate by coordinate. This gives us `u + v`. -/
instance : Add Vec where
  add u v := ⟨u.x + v.x, u.y + v.y⟩

/-- Subtract two vectors coordinate by coordinate. This gives us `u - v`. -/
instance : Sub Vec where
  sub u v := ⟨u.x - v.x, u.y - v.y⟩

/-- The dot product of two vectors. -/
def dot (u v : Vec) : Rat :=
  u.x * v.x + u.y * v.y

/--
The squared length of a vector.

If a vector has coordinates `(x, y)`, its length is `sqrt (x ^ 2 + y ^ 2)`,
so its squared length is `x ^ 2 + y ^ 2`. Working with the square keeps
everything in exact rational arithmetic.
-/
def normSq (u : Vec) : Rat :=
  u.x ^ 2 + u.y ^ 2

/--
Two vectors are perpendicular when their dot product is zero.

For nonzero vectors this is exactly the usual right-angle condition: the
dot product also equals `|u| * |v| * cos θ`, and `cos θ = 0` precisely when
`θ` is a right angle. The zero vector counts as perpendicular to everything
under this definition, which is harmless here because the theorem below is
still true for it.
-/
def Perpendicular (u v : Vec) : Prop :=
  dot u v = 0

/--
Step 1 of the proof: expanding the squared length of a sum.

For any two vectors, perpendicular or not,

  `|u + v| ^ 2 = |u| ^ 2 + |v| ^ 2 + 2 * (u · v)`.

The extra term `2 * (u · v)` is the "cross term". The whole content of the
Pythagorean theorem is that this cross term vanishes at a right angle.
-/
theorem normSq_add_expand (u v : Vec) :
    normSq (u + v) = normSq u + normSq v + 2 * dot u v := by
  -- Unfold the definitions so the goal is a statement about coordinates.
  show (u.x + v.x) ^ 2 + (u.y + v.y) ^ 2
      = (u.x ^ 2 + u.y ^ 2) + (v.x ^ 2 + v.y ^ 2)
        + 2 * (u.x * v.x + u.y * v.y)
  -- This is a polynomial identity in four rational variables: expand both
  -- sides and the terms match. Lean's `grind` tactic does that expansion
  -- and rearrangement, and the kernel then checks the resulting proof term.
  grind

/--
Step 2 of the proof: the same expansion for a difference.

  `|u - v| ^ 2 = |u| ^ 2 + |v| ^ 2 - 2 * (u · v)`.

This is the version a triangle needs, because the hypotenuse vector is a
difference of the two leg vectors.
-/
theorem normSq_sub_expand (u v : Vec) :
    normSq (u - v) = normSq u + normSq v - 2 * dot u v := by
  show (u.x - v.x) ^ 2 + (u.y - v.y) ^ 2
      = (u.x ^ 2 + u.y ^ 2) + (v.x ^ 2 + v.y ^ 2)
        - 2 * (u.x * v.x + u.y * v.y)
  grind

/--
The Pythagorean theorem, vector form.

If `u` and `v` are perpendicular, then the squared length of `u + v` is the
sum of the squared lengths of `u` and `v`. In high-school notation, if the
legs of a right triangle have lengths `a` and `b` and the hypotenuse has
length `c`, this says `a ^ 2 + b ^ 2 = c ^ 2`.
-/
theorem pythagorean_vectors (u v : Vec) (h : Perpendicular u v) :
    normSq (u + v) = normSq u + normSq v := by
  calc
    normSq (u + v) = normSq u + normSq v + 2 * dot u v :=
      normSq_add_expand u v
    _ = normSq u + normSq v + 2 * 0 := by
      -- Perpendicular means the dot product is zero, so the cross term dies.
      rw [h]
    _ = normSq u + normSq v := by
      grind

/-- The squared distance between two points in the plane. -/
def distSq (p q : Vec) : Rat :=
  normSq (q - p)

/--
The Pythagorean theorem, triangle form.

Let `p`, `q`, `r` be points, and suppose the angle at `p` is a right angle,
meaning the leg vectors `q - p` and `r - p` are perpendicular. Then the
squared length of the hypotenuse `q` to `r` equals the sum of the squared
lengths of the two legs.
-/
theorem pythagorean_triangle (p q r : Vec)
    (h : Perpendicular (q - p) (r - p)) :
    distSq q r = distSq p q + distSq p r := by
  -- The hypotenuse vector `r - q` is the difference of the two leg vectors:
  -- `(r - p) - (q - p) = r - q`. Both sides have the same coordinates.
  have hvec : r - q = (r - p) - (q - p) := by
    obtain ⟨px, py⟩ := p
    obtain ⟨qx, qy⟩ := q
    obtain ⟨rx, ry⟩ := r
    show (⟨rx - qx, ry - qy⟩ : Vec)
        = ⟨(rx - px) - (qx - px), (ry - py) - (qy - py)⟩
    congr 1 <;> grind
  calc
    distSq q r = normSq ((r - p) - (q - p)) := by
      rw [distSq, hvec]
    _ = normSq (r - p) + normSq (q - p) - 2 * dot (r - p) (q - p) :=
      normSq_sub_expand (r - p) (q - p)
    _ = normSq (r - p) + normSq (q - p) - 2 * 0 := by
      -- The dot product is symmetric, and `h` says it is zero.
      have hdot : dot (r - p) (q - p) = 0 := by
        have h' : (q - p).x * (r - p).x + (q - p).y * (r - p).y = 0 := h
        show (r - p).x * (q - p).x + (r - p).y * (q - p).y = 0
        -- Coordinatewise, this is `h'` with each product flipped.
        grind
      rw [hdot]
    _ = distSq p q + distSq p r := by
      rw [distSq, distSq]
      grind

/--
The classical `a ^ 2 + b ^ 2 = c ^ 2` shape, as a sanity check.

A vector with horizontal component `a` and vertical component `b` has
squared length `a ^ 2 + b ^ 2`. So if `c` is its length, `c ^ 2` equals
`a ^ 2 + b ^ 2`.
-/
theorem normSq_mk (a b : Rat) : normSq ⟨a, b⟩ = a ^ 2 + b ^ 2 :=
  rfl

/-- The familiar 3-4-5 triangle: `3 ^ 2 + 4 ^ 2 = 25 = 5 ^ 2`. -/
example : normSq ⟨3, 4⟩ = 25 := by
  show (3 : Rat) ^ 2 + (4 : Rat) ^ 2 = 25
  grind

/--
A concrete right triangle checked end to end: legs from the origin to
`(3, 0)` and `(0, 4)`, hypotenuse from `(3, 0)` to `(0, 4)`, whose squared
length is `25 = 9 + 16`.
-/
example :
    distSq ⟨3, 0⟩ ⟨0, 4⟩ = distSq ⟨0, 0⟩ ⟨3, 0⟩ + distSq ⟨0, 0⟩ ⟨0, 4⟩ :=
  pythagorean_triangle ⟨0, 0⟩ ⟨3, 0⟩ ⟨0, 4⟩ (by show ((3 : Rat) - 0) * (0 - 0) + (0 - 0) * (4 - 0) = 0; grind)

end Vec

-- These two lines make Lean report exactly which axioms each proof depends
-- on. The expected output lists only Lean's three standard built-in axioms
-- (`propext`, `Classical.choice`, `Quot.sound`), which ship with Lean
-- itself and are pulled in by the `grind` tactic. Crucially there is no
-- `sorryAx`, which is what a `sorry` would leave behind, and this file
-- declares no new axioms of its own.
#print axioms Vec.pythagorean_vectors
#print axioms Vec.pythagorean_triangle
