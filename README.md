# Pythagoras in Lean 4

A complete, compiling Lean 4 proof of the Pythagorean theorem, with a
plain-English walkthrough and a beginner-friendly introduction to Lean.

## How to check it

Versions used:

- Lean 4.36.0 (stable toolchain, see `lean-toolchain`)
- Mathlib v4.36.0 (see `lakefile.toml`)

Check the proof with:

```sh
lake build
```

That compiles the whole project. To check only the proof file, run:

```sh
lake env lean Pythagoras/Basic.lean
```

The proof compiles with no errors, no `sorry`, and no new axioms.
The `#print axioms` commands at the end of `Pythagoras/Basic.lean`
report only the three standard axioms of Lean's logic (`propext`,
`Classical.choice`, `Quot.sound`). A `sorry` would show up as the
extra axiom `sorryAx`, and it does not appear.

## What is proved

The file `Pythagoras/Basic.lean` proves the theorem in three forms,
from the most abstract to the most concrete:

1. `pythagoras_coord`: the coordinate identity. For real numbers
   `a, b, c, d` with `a * c + b * d = 0`,
   `(a + c)^2 + (b + d)^2 = a^2 + b^2 + c^2 + d^2`.
2. `pythagoras`: the vector form. For orthogonal vectors `x` and `y`
   in any real inner product space,
   `||x + y||^2 = ||x||^2 + ||y||^2`.
3. `pythagoras_triangle`: the classical right triangle in the plane.
   With the right angle at the origin, one leg to `(a, 0)` and the
   other to `(0, b)`, the squared distance between `(a, 0)` and
   `(0, b)` equals the sum of the squared leg lengths.
4. `pythagoras_345`: the 3-4-5 triangle, checked exactly. The
   distance from `(3, 0)` to `(0, 4)` is `5`.

The proofs use real steps. The squared norm of a sum is expanded
through the inner product, the cross terms cancel by orthogonality,
and the triangle version is derived from the vector version. Nothing
is a one-line restatement of an existing library theorem.

## Walkthrough: how the proof works

### Step 1. A squared length is an inner product with itself

The first lemma, `norm_add_sq_expanded`, says:

```lean
‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫_ℝ
```

In words: the squared length of the sum of two vectors equals the sum
of their squared lengths, plus twice their inner product. The inner
product `⟪x, y⟫_ℝ` is the dot product, generalized to any space with
angles and lengths. The proof works by rewriting each squared norm as
an inner product of a vector with itself (`real_inner_self_eq_norm_sq`),
then splitting `⟪x + y, x + y⟫` into four pieces with
`inner_add_add_self`:

```text
⟪x + y, x + y⟫ = ⟪x, x⟫ + ⟪x, y⟫ + ⟪y, x⟫ + ⟪y, y⟫
```

The two mixed terms are equal (`real_inner_comm`), so they combine
into `2 * ⟪x, y⟫`. The tactic `ring` finishes the remaining algebra.
This is exactly the high-school expansion
`(a + b)^2 = a^2 + 2ab + b^2`, lifted to vectors.

### Step 2. Orthogonality kills the cross term

The main theorem, `pythagoras`, adds one hypothesis: the vectors are
orthogonal, so their inner product is zero:

```lean
theorem pythagoras (x y : E) (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
```

Rewriting with the expansion from Step 1 turns the goal into
`‖x‖^2 + ‖y‖^2 + 2 * 0 = ‖x‖^2 + ‖y‖^2`, which closes by simplifying
`2 * 0` to `0`. The geometry is visible here: Pythagoras is the
statement that the cross term vanishes exactly when the angle is a
right angle.

### Step 3. The hypotenuse form

`pythagoras_sub` restates the result for a difference:

```lean
‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
```

In a triangle, the two legs are the vectors `x` and `y` from the
right-angle corner, and the hypotenuse is the vector joining their
far ends, which is `x - y`. The proof applies `pythagoras` to `x`
and `-y`: the inner product `⟪x, -y⟫` is `-⟪x, y⟫`, hence also
zero, and `‖x + (-y)‖` is `‖x - y‖` after rewriting subtraction as
addition of the negative.

### Step 4. The same algebra in coordinates

`pythagoras_coord` is the schoolbook version. If the dot product
`a * c + b * d` is zero, expanding `(a + c)^2 + (b + d)^2` by hand
gives `a^2 + b^2 + c^2 + d^2` plus `2 * (a * c + b * d)`. The
hypothesis makes that last part zero. In Lean the expansion is done
by the `ring` tactic inside a `have`, and the hypothesis is then
rewritten away, exactly as in Step 2. This step is included so a
reader who knows no vector geometry can still follow the whole
argument with ordinary algebra.

### Step 5. The triangle in the plane

`pythagoras_triangle` puts the right angle at the origin of the
Euclidean plane (`EuclideanSpace ℝ (Fin 2)`, the plane with the
usual dot product). The legs are the single-coordinate vectors
`EuclideanSpace.single 0 a` (the vector with `a` in the first
coordinate and `0` elsewhere) and `EuclideanSpace.single 1 b`:

```lean
dist (EuclideanSpace.single (0 : Fin 2) a)
    (EuclideanSpace.single (1 : Fin 2) b) ^ 2
  = dist 0 (EuclideanSpace.single (0 : Fin 2) a) ^ 2
    + dist 0 (EuclideanSpace.single (1 : Fin 2) b) ^ 2
```

Two facts do the work. First, the legs are orthogonal: the inner
product of a single-coordinate vector with any vector picks out one
coordinate (`EuclideanSpace.inner_single_left`), and the other leg
is zero in that coordinate, so the product is zero. Second, a
distance is a norm of a difference (`dist_eq_norm`), so the goal
becomes exactly the hypotenuse form from Step 3, and
`pythagoras_sub` finishes it.

### Step 6. The 3-4-5 check

`pythagoras_345` verifies the most famous example: the distance
between the points `(3, 0)` and `(0, 4)` is `5`. It applies the
triangle theorem with `a = 3` and `b = 4`, computes the two leg
lengths (the norm of a single-coordinate vector is the absolute
value of its entry, by `PiLp.norm_single`, so the legs are `3` and
`4`), and gets `d^2 = 5^2` for the unknown distance `d`.
Since a distance is never negative, `d = 5` follows from
`sq_eq_sq_iff_eq_or_eq_neg` (the negative case contradicts
nonnegativity).

## A beginner's guide to Lean

### What is a proof assistant?

Lean is a proof assistant: a programming language in which you can
write mathematical definitions and proofs, and a program that checks
every step of the proof for you. When Lean accepts a proof, the
statement is guaranteed to follow from the axioms, with no hidden
gaps. A proof in Lean is not an essay that a human grades; it is a
program that a machine verifies.

### Types and propositions

Everything in Lean has a type. The number `3` has type `ℕ` (natural
number) or `ℝ` (real number), depending on context. A mathematical
statement is also a type: the type of its proofs. The statement
`2 + 2 = 4` is a type, and a proof of it is a value of that type.
So "proving a theorem" and "writing a program that produces a value
of a given type" are the same activity in Lean. This idea is called
propositions as types, and it is what makes machine checking
possible: Lean's type checker is the proof checker.

The theorem `pythagoras` above is a function. It takes two vectors
`x` and `y`, plus a proof `h` that their inner product is zero, and
returns a proof that `‖x + y‖^2 = ‖x‖^2 + ‖y‖^2`. The hypothesis is
just another argument, and the conclusion is the return type.

### Tactics

Most Lean proofs are written with tactics: commands that transform
the goal step by step. A few that appear in this file:

- `rw [lemma]` rewrites the goal using an equation, left to right
  (or right to left with `←`).
- `have h : statement := by ...` proves a helper fact and names it
  so later steps can use it.
- `ring` proves identities in commutative rings by normalizing both
  sides, for example `(a + c)^2 = a^2 + 2*a*c + c^2`.
- `simp` simplifies the goal using a database of basic lemmas.
- `norm_num` computes with concrete numbers, for example
  `3^2 + 4^2 = 5^2`.
- `exact proof` closes the goal when you already have a proof of
  exactly the statement needed.

A tactic proof is read from the top as a sequence of small moves,
each one justified. The proof state (the current goal and hypotheses)
is visible at every step in an editor, which is how you develop a
proof interactively: you always know what remains to be shown.

### The kernel: who checks the checker?

Tactics are convenient, but they are not trusted. Every tactic
produces a proof term, a low-level object built from a small set of
primitive rules, and Lean's kernel re-checks that term from scratch.
The kernel is a small, carefully written piece of code, and it is the
only part of the system that has to be correct for a proof to be
sound. A bug in a tactic can make a proof attempt fail or produce
nonsense, but it cannot make the kernel accept a false statement,
because the kernel checks the final term independently.

The `#print axioms` command asks Lean to list every axiom a theorem
depends on. Mathematics in Lean rests on three standard axioms of
classical logic: `propext` (propositional extensionality), and
`Classical.choice` and `Quot.sound`. A `sorry` is a placeholder that
lets an incomplete proof compile, and it shows up as the axiom
`sorryAx`. This project has no `sorry` and adds no axioms of its own.

### What is Mathlib?

Mathlib is the community library of formalized mathematics for Lean,
one of the largest bodies of machine-checked mathematics in the
world. It contains the definitions and theorems this proof builds on:
real numbers, inner product spaces, Euclidean spaces, and thousands of
lemmas about them. When you write `import Mathlib...`, you are
loading that library. A new user does not have to rebuild real
analysis from scratch; Mathlib already contains it, and the work is
to combine its pieces into the theorem you want.

## Where Lean is used beyond this proof

- **Research mathematics.** Large results have been fully formalized
  in Lean, including the proof of Fermat's Last Theorem (in progress
  as a community project) and the liquid tensor experiment in
  condensed mathematics. Formalization turns a published proof into a
  machine-checked artifact that can be reused with certainty.
- **Verifying software and hardware.** The same machinery that checks
  a math proof can check that a program meets its specification, or
  that a hardware design behaves as intended. Proof assistants are
  used for compilers, cryptographic code, and safety-critical systems
  where a bug is expensive.
- **Cryptography.** Protocols and primitives are formalized to prove
  security properties, so that a claimed security argument can be
  checked rather than taken on trust.
- **AI theorem proving.** Systems that search for proofs, including
  recent AI models, target Lean because its kernel gives an
  unambiguous yes or no for every candidate proof. A model can
  propose thousands of attempts, and only the ones the kernel accepts
  count.
- **Teaching.** Lean is used in university courses to teach proof
  itself: students write proofs that the machine checks immediately,
  so a wrong step is caught at once and a correct proof is certain.
  The natural number game and similar interactive tutorials are built
  on this idea.

## Project layout

```text
Pythagoras/Basic.lean   the proof (all theorems and the axiom audit)
Pythagoras.lean          library root, imports Pythagoras.Basic
Main.lean                tiny executable entry point
lakefile.toml            project setup, Mathlib v4.36.0
lean-toolchain           Lean 4.36.0
README.md                this file
```

## License

MIT. See `LICENSE`.
