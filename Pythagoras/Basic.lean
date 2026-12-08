/-
  Pythagoras in Lean 4
  =====================

  This file proves the Pythagorean theorem in three forms:

  1. `pythagoras_coord`: the coordinate identity. For real numbers
     a, b, c, d with a * c + b * d = 0,
       (a + c)^2 + (b + d)^2 = a^2 + b^2 + c^2 + d^2.
  2. `pythagoras`: the vector form. For orthogonal vectors x, y in a
     real inner product space,
       ||x + y||^2 = ||x||^2 + ||y||^2.
  3. `pythagoras_triangle`: the classical right triangle in the plane.
     The squared distance between (a, 0) and (0, b) equals the sum of
     the squared distances from the origin to each point, and the
     3-4-5 example checks out exactly.

  The proof uses real steps, not a one line alias of a library theorem:
  the squared norm of a sum is expanded through the inner product,
  the cross terms cancel by orthogonality, and the triangle version is
  derived from the vector version. There is no `sorry` anywhere, and
  `#print axioms` at the end shows that only the three standard
  axioms of Lean's logic are used (propext, Classical.choice,
  Quot.sound). No new axioms are introduced.
-/

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped InnerProductSpace

/-- Expansion of a squared norm, proved by hand from the inner product.

    ||x + y||^2 = ||x||^2 + ||y||^2 + 2 * <x, y>.

    The idea: a squared norm is an inner product of a vector with
    itself, and the inner product is bilinear, so <x + y, x + y>
    splits into four pieces. Two of them are the squared norms of x
    and y; the other two are both <x, y>. -/
theorem norm_add_sq_expanded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq (x + y), ← real_inner_self_eq_norm_sq x,
    ← real_inner_self_eq_norm_sq y, inner_add_add_self, real_inner_comm x y]
  ring

/-- The Pythagorean theorem for vectors.

    If x and y are orthogonal, meaning their inner product is zero,
    then the squared length of the diagonal x + y is the sum of the
    squared lengths of the sides. -/
theorem pythagoras {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_expanded, h, mul_zero, add_zero]

/-- The hypotenuse form: the squared length of the difference of two
    orthogonal vectors is the sum of their squared lengths.

    In a right triangle with legs x and y, the hypotenuse is the
    vector x - y, so this is the statement one draws on paper. -/
theorem pythagoras_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (h : ⟪x, y⟫_ℝ = 0) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h' : ⟪x, -y⟫_ℝ = 0 := by rw [inner_neg_right, h, neg_zero]
  have h2 := pythagoras x (-y) h'
  rwa [← sub_eq_add_neg, norm_neg] at h2

/-- The coordinate identity behind the theorem.

    If (a, b) and (c, d) are perpendicular, meaning a * c + b * d = 0,
    then the squared length of their sum is the sum of their squared
    lengths. Expanding the left side gives a^2 + b^2 + c^2 + d^2 plus
    twice the dot product, and the dot product is zero by hypothesis. -/
theorem pythagoras_coord (a b c d : ℝ) (h : a * c + b * d = 0) :
    (a + c) ^ 2 + (b + d) ^ 2 = a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2) := by
  have expand : (a + c) ^ 2 + (b + d) ^ 2
      = a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2) + 2 * (a * c + b * d) := by ring
  rw [expand, h, mul_zero, add_zero]

/-- The classical right triangle in the Euclidean plane.

    Take the right angle at the origin, one leg along the x axis
    (the vector with `a` in the first coordinate and `0` elsewhere),
    the other leg along the y axis (the vector with `b` in the second
    coordinate). The squared distance between the two far vertices
    (the hypotenuse squared) equals the sum of the squared leg
    lengths. -/
theorem pythagoras_triangle (a b : ℝ) :
    dist (EuclideanSpace.single (0 : Fin 2) a)
        (EuclideanSpace.single (1 : Fin 2) b) ^ 2
      = dist 0 (EuclideanSpace.single (0 : Fin 2) a) ^ 2
        + dist 0 (EuclideanSpace.single (1 : Fin 2) b) ^ 2 := by
  -- The two leg vectors are orthogonal: the first has a nonzero
  -- entry only in coordinate 0, the second only in coordinate 1.
  have horth : ⟪EuclideanSpace.single (0 : Fin 2) a,
      EuclideanSpace.single (1 : Fin 2) b⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  -- A distance is the norm of a difference, so this is the
  -- hypotenuse form of the vector theorem.
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, zero_sub, zero_sub, norm_neg,
    norm_neg]
  exact pythagoras_sub _ _ horth

/-- The 3-4-5 triangle, checked exactly: the distance between the
    points (3, 0) and (0, 4) is 5. -/
theorem pythagoras_345 :
    dist (EuclideanSpace.single (0 : Fin 2) (3 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (4 : ℝ)) = 5 := by
  have htri := pythagoras_triangle (3 : ℝ) (4 : ℝ)
  have hleg1 : dist (0 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (3 : ℝ)) = 3 := by
    rw [dist_eq_norm, zero_sub, norm_neg]
    simp
  have hleg2 : dist (0 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (1 : Fin 2) (4 : ℝ)) = 4 := by
    rw [dist_eq_norm, zero_sub, norm_neg]
    simp
  have hsq : dist (EuclideanSpace.single (0 : Fin 2) (3 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (4 : ℝ)) ^ 2 = 5 ^ 2 := by
    rw [htri, hleg1, hleg2]; norm_num
  have hnonneg : 0 ≤ dist (EuclideanSpace.single (0 : Fin 2) (3 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (4 : ℝ)) := dist_nonneg
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · exact h
  · linarith

/- Axiom audit: only the three standard axioms of Lean may appear.
    `sorry` would add `sorryAx` here, and it does not. -/
#print axioms pythagoras
#print axioms pythagoras_sub
#print axioms pythagoras_coord
#print axioms pythagoras_triangle
#print axioms pythagoras_345
