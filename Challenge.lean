module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# An effective series for the sharp Lieb–Oxford constant

Let `P` be a symmetric probability law for `N` points in three-dimensional space, and let `ρ`
be the density of its expected counting measure, so that `∫ ρ = N`. The indirect Coulomb
energy of `P` is the expected pair energy minus the direct energy of `ρ`:

`E_ind(P) = E ∑_{i<j} 1/|xᵢ - xⱼ| - (1/2) ∬ ρ(x) ρ(y) / |x - y| dx dy`.

The Lieb–Oxford inequality is `E_ind(P) ≥ -C ∫ ρ^(4/3)`. The sharp constant `C_LO` is the least
`C` that is valid for every `N ≥ 1` and every such law with finite terms.

The theorems below express `C_LO` by explicit rational numbers `b n`.

* `sharp_constant`: `C_LO = b 1 + ∑_{n≥1} (b (n+1) - b n)`, and the series converges absolutely.
* `two_sided_bound`: `b n < Λ ≤ C_LO ≤ b n + 12/2^n`, where `Λ` is the least constant for
  exactly `3 · 2^(3n)` points.
* `symmetric_witness`: a symmetric law on `3 · 2^(3n)` points violates the bound with `C = b n`.
* `truncation_error`: `b (p+4)` is within `2^(-p)` of `C_LO`.
* `particle_reduction`: the least constant for `3M` points is within `5 M^(-1/3)` of `C_LO`.
* `fixed_particle_number`: a similar rational number for each fixed number of points.

**The numbers `b n`.** Fix `t = 2^n`. A *table* has `Q` rows with `K = 3t³` slots. Each slot is
empty or holds a cell of a cubic grid. A row stands for one configuration of points and the
table for the uniform mixture of its rows. The score of a table is a rational number. If it is
positive, it is a lower estimate for `-E_ind / ∫ ρ^(4/3)`. If the energy estimate of the table is
not positive, the score is set to zero and gives no lower estimate. The number `b n` is a weighted
average of all scores that is close to the largest one. The sums are finite but far too large to
evaluate, so the series is an effective description of `C_LO` and not a practical way to compute
its decimals. No closed form is claimed.
-/

@[expose] public noncomputable section
namespace LiebOxfordConstant
open MeasureTheory
open scoped ENNReal

/-! ### Laws, densities and energies -/

/-- Points of three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ}

/-- The expected counting measure of a law `P` on configurations of `N` points: the sum of the
laws of the single points. Its total mass is `N` when `P` is a probability measure. -/
def intensity (P : Measure (Fin N → Point)) : Measure Point :=
  ∑ i, P.map fun x => x i

/-- The one-particle density `ρ`: the Radon–Nikodym derivative of the expected counting measure
with respect to Lebesgue measure. -/
def density (P : Measure (Fin N → Point)) : Point → ℝ≥0∞ :=
  (intensity P).rnDeriv volume

/-- The expected pair energy `E ∑_{i<j} 1/|xᵢ - xⱼ|`. A pair of coinciding points has infinite
energy, since `0⁻¹ = ∞` in the extended nonnegative reals. -/
def pairEnergy (P : Measure (Fin N → Point)) : ℝ≥0∞ :=
  ∫⁻ x, ∑ i, ∑ j, if i < j then (edist (x i) (x j))⁻¹ else 0 ∂P

/-- The direct energy `(1/2) ∬ ρ(x) ρ(y) / |x - y| dx dy`. -/
def directEnergy (P : Measure (Fin N → Point)) : ℝ≥0∞ :=
  (∫⁻ x, ∫⁻ y, density P x * density P y * (edist x y)⁻¹) / 2

/-- The integral `∫ ρ^(4/3)`. -/
def densityIntegral (P : Measure (Fin N → Point)) : ℝ≥0∞ :=
  ∫⁻ x, density P x ^ (4 / 3 : ℝ)

/-- The laws in the inequality: probability measures on configurations that are invariant under
permutations of the points, whose expected counting measure has a density, and for which the
three terms of the inequality are finite. -/
structure Admissible (P : Measure (Fin N → Point)) : Prop where
  /-- `P` is a probability measure. -/
  probability : IsProbabilityMeasure P
  /-- `P` is invariant under every permutation of the points. -/
  symmetric : ∀ σ : Equiv.Perm (Fin N), P.map (fun x => x ∘ σ) = P
  /-- The expected counting measure has a density. -/
  absolutelyContinuous : intensity P ≪ volume
  /-- The pair energy is finite. -/
  pair_finite : pairEnergy P ≠ ∞
  /-- The direct energy is finite. -/
  direct_finite : directEnergy P ≠ ∞
  /-- The integral of `ρ^(4/3)` is finite. -/
  integral_finite : densityIntegral P ≠ ∞

/-- The indirect energy: the pair energy minus the direct energy. -/
def indirectEnergy (P : Measure (Fin N → Point)) : ℝ :=
  (pairEnergy P).toReal - (directEnergy P).toReal

/-- The Lieb–Oxford inequality with constant `c` holds for all admissible laws of `N` points. -/
def ValidAt (N : ℕ) (c : ℝ) : Prop :=
  ∀ P : Measure (Fin N → Point), Admissible P →
    -c * (densityIntegral P).toReal ≤ indirectEnergy P

/-- The Lieb–Oxford inequality with constant `c` holds for every positive number of points. -/
def Valid (c : ℝ) : Prop := ∀ N : ℕ, 0 < N → ValidAt N c

/-! ### The finite sums -/

/-- The scale `t = 2^n`. -/
def scale (n : ℕ) : ℕ := 2 ^ n

/-- The number of slots in a row, `K = 3t³`. -/
def slots (n : ℕ) : ℕ := 3 * scale n ^ 3

/-- The number of cells along each side of the grid, `32 t¹⁸`. -/
def side (n : ℕ) : ℕ := 32 * scale n ^ 18

/-- The number of rows, `Q = K (side³ + 1) t⁶`. -/
def rows (n : ℕ) : ℕ := slots n * (side n ^ 3 + 1) * scale n ^ 6

/-- The side length `h = 1/(32 t¹¹)` of a cell. -/
def spacing (n : ℕ) : ℚ := 1 / (32 * (scale n : ℚ) ^ 11)

/-- The radius `s = 1/t²` over which a point is spread. -/
def spread (n : ℕ) : ℚ := 1 / (scale n : ℚ) ^ 2

/-- A cell of the cubic grid, given by its three integer coordinates. -/
abbrev Cell (n : ℕ) := Fin (side n) × Fin (side n) × Fin (side n)

/-- A table with `rows n` rows and `slots n` slots in each row. A slot is empty (`none`) or
holds a cell. The same cell may occur more than once. -/
abbrev Table (n : ℕ) := Fin (rows n) → Fin (slots n) → Option (Cell n)

variable {n : ℕ}

/-- The distance between two cells, rounded down: `h ⌊|i - j|⌋` with the Euclidean norm. -/
def distance (i j : Cell n) : ℚ :=
  spacing n * Nat.sqrt
    (Nat.dist i.1 j.1 ^ 2 + Nat.dist i.2.1 j.2.1 ^ 2 + Nat.dist i.2.2 j.2.2 ^ 2)

/-- A lower estimate for the Coulomb kernel, used in the direct energy. -/
def lowerKernel (i j : Cell n) : ℚ := 1 / (distance i j + 3 * spacing n + 2 * spread n)

/-- An upper estimate for the Coulomb kernel, used in the pair energy. -/
def upperKernel (i j : Cell n) : ℚ := 1 / max (spread n / 2) (distance i j - 2 * spacing n)

/-- The number of slots of the table that hold the cell `i`. -/
def count (w : Table n) (i : Cell n) : ℕ :=
  ∑ a, ∑ u, if w a u = some i then 1 else 0

/-- The upper kernel at two slots. It is zero if one of them is empty. -/
def slotKernel : Option (Cell n) → Option (Cell n) → ℚ
  | some i, some j => upperKernel i j
  | _, _ => 0

/-- The energy estimate `G(w)`: the direct term minus the mean pair term of a row. The first sum
includes `i = j`. The second runs over pairs of slots in the same row. -/
def energy (w : Table n) : ℚ :=
  (∑ i, ∑ j, (count w i : ℚ) * count w j * lowerKernel i j) / (2 * (rows n : ℚ) ^ 2) -
    (∑ a, ∑ u, ∑ v, if u < v then slotKernel (w a u) (w a v) else 0) / rows n

/-- The least natural number whose cube is at least `m`. -/
def ceilCubeRoot (m : ℕ) : ℕ :=
  Nat.find (show ∃ j : ℕ, m ≤ j ^ 3 from ⟨m, Nat.le_self_pow (by decide) _⟩)

/-- The estimate for `∫ ρ^(4/3)`, with cube roots rounded up:
`(1/(h Q²)) ∑ᵢ cᵢ ⌈(Q² cᵢ)^(1/3)⌉`, where `cᵢ` is the count of the cell `i`. -/
def densitySum (w : Table n) : ℚ :=
  (∑ i, (count w i : ℚ) * ceilCubeRoot (rows n ^ 2 * count w i)) /
    (spacing n * (rows n : ℚ) ^ 2)

/-- The score of a table. The empty table has score `0`, since division by zero gives zero. -/
def score (w : Table n) : ℚ := max (energy w) 0 / densitySum w

/-- The exponent `p = 16 t K Q ⌈log₂ (side³ + 1)⌉` of the weights in `b n`. -/
def exponent (n : ℕ) : ℕ :=
  16 * scale n * (Nat.clog 2 (side n ^ 3 + 1) * slots n * rows n)

/-- The rational number `b n = ∑ S(w)^(p+1) / ∑ S(w)^p`, where `S(w)` is the score and `w` runs
over all tables. -/
def b (n : ℕ) : ℚ :=
  (∑ w : Table n, score w ^ (exponent n + 1)) / ∑ w : Table n, score w ^ exponent n

/-- The tables in which every row has at most `N` occupied slots. -/
abbrev SparseTable (n N : ℕ) :=
  {w : Table n // ∀ a, (Finset.univ.filter fun u => w a u ≠ none).card ≤ N}

/-- The rational number for exactly `N` points. It is `b n` if a row has at most `N` slots.
Otherwise it is the quotient that defines `b (n+1)`, with both sums restricted to the tables
with at most `N` occupied slots in every row. -/
def bFixed (n N : ℕ) : ℚ :=
  if slots n ≤ N then b n else
    (∑ w : SparseTable (n + 1) N, score w.1 ^ (exponent (n + 1) + 1)) /
      ∑ w : SparseTable (n + 1) N, score w.1 ^ exponent (n + 1)

/-! ### The results -/

/-- **The sharp constant.** The least constant in the Lieb–Oxford inequality for all numbers of
points is `b 1 + ∑_{n≥1} (b (n+1) - b n)`. The series converges absolutely. -/
theorem sharp_constant :
    IsLeast {c | Valid c} ((b 1 : ℝ) + ∑' n : ℕ, ((b (n + 2) : ℝ) - b (n + 1))) ∧
      Summable fun n : ℕ => |(b (n + 2) : ℝ) - b (n + 1)| :=
  sorry

/-- **Two-sided bound.** Let `C` be the sharp constant and `n ≥ 1`. There is a least constant
`Λ` for exactly `3 · 2^(3n)` points, and `b n < Λ ≤ C ≤ b n + 12/2^n`. The upper bound covers
all numbers of points. -/
theorem two_sided_bound {C : ℝ} (hC : IsLeast {c | Valid c} C) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3 * 2 ^ (3 * n)) c} Λ ∧
      (b n : ℝ) < Λ ∧ Λ ≤ C ∧ C ≤ (b n : ℝ) + 12 / 2 ^ n :=
  sorry

/-- **Symmetric witness.** Some admissible law on `3 · 2^(3n)` points violates the inequality
with the constant `b n`. -/
theorem symmetric_witness (n : ℕ) :
    ∃ P : Measure (Fin (3 * 2 ^ (3 * n)) → Point), Admissible P ∧
      indirectEnergy P < -(b n : ℝ) * (densityIntegral P).toReal :=
  sorry

/-- **Truncation error.** The rational number `b (p+4)` lies below the sharp constant by less
than `2^(-p)`. -/
theorem truncation_error {C : ℝ} (hC : IsLeast {c | Valid c} C) (p : ℕ) :
    0 < C - b (p + 4) ∧ C - b (p + 4) < 1 / 2 ^ p :=
  sorry

/-- **Particle reduction.** For `M ≥ 1`, the least constant for exactly `3M` points exists and
is at most `5 M^(-1/3)` below the sharp constant `C`. -/
theorem particle_reduction {C : ℝ} (hC : IsLeast {c | Valid c} C) {M : ℕ} (hM : 1 ≤ M) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3 * M) c} Λ ∧
      0 ≤ C - Λ ∧ C - Λ ≤ 5 * (M : ℝ) ^ (-(1 / 3) : ℝ) :=
  sorry

/-- **Fixed number of points.** For `n, N ≥ 1`, the least constant for exactly `N` points exists
and lies between `bFixed n N` and `bFixed n N + 12/2^n`. -/
theorem fixed_particle_number {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt N c} Λ ∧
      0 ≤ Λ - bFixed n N ∧ Λ - bFixed n N ≤ 12 / 2 ^ n :=
  sorry

end LiebOxfordConstant
