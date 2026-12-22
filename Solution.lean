module
public import ProofAtlas.LiebOxford.Bridge

/-!
# An effective series for the sharp Lieb–Oxford constant

The statements agree with `Challenge.lean`, which contains every definition they use. The module
`Bridge` derives them from the theorems of the library.
-/

@[expose] public noncomputable section
namespace LiebOxfordConstant
open MeasureTheory
open scoped ENNReal
variable {N : ℕ}
variable {n : ℕ}

/-! ### The results -/

/-- **The sharp constant.** The least constant in the Lieb–Oxford inequality for all numbers of
points is `b 1 + ∑_{n≥1} (b (n+1) - b n)`. The series converges absolutely. -/
theorem sharp_constant :
    IsLeast {c | Valid c} ((b 1 : ℝ) + ∑' n : ℕ, ((b (n + 2) : ℝ) - b (n + 1))) ∧
      Summable fun n : ℕ => |(b (n + 2) : ℝ) - b (n + 1)| :=
  constant_series

/-- **Two-sided bound.** Let `C` be the sharp constant and `n ≥ 1`. There is a least constant
`Λ` for exactly `3 · 2^(3n)` points, and `b n < Λ ≤ C ≤ b n + 12/2^n`. The upper bound covers
all numbers of points. -/
theorem two_sided_bound {C : ℝ} (hC : IsLeast {c | Valid c} C) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3 * 2 ^ (3 * n)) c} Λ ∧
      (b n : ℝ) < Λ ∧ Λ ≤ C ∧ C ≤ (b n : ℝ) + 12 / 2 ^ n :=
  level_bound hC hn

/-- **Symmetric witness.** Some admissible law on `3 · 2^(3n)` points violates the inequality
with the constant `b n`. -/
theorem symmetric_witness (n : ℕ) :
    ∃ P : Measure (Fin (3 * 2 ^ (3 * n)) → Point), Admissible P ∧
      indirectEnergy P < -(b n : ℝ) * (densityIntegral P).toReal :=
  level_witness n

/-- **Truncation error.** The rational number `b (p+4)` lies below the sharp constant by less
than `2^(-p)`. -/
theorem truncation_error {C : ℝ} (hC : IsLeast {c | Valid c} C) (p : ℕ) :
    0 < C - b (p + 4) ∧ C - b (p + 4) < 1 / 2 ^ p :=
  series_error hC p

/-- **Particle reduction.** For `M ≥ 1`, the least constant for exactly `3M` points exists and
is at most `5 M^(-1/3)` below the sharp constant `C`. -/
theorem particle_reduction {C : ℝ} (hC : IsLeast {c | Valid c} C) {M : ℕ} (hM : 1 ≤ M) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3 * M) c} Λ ∧
      0 ≤ C - Λ ∧ C - Λ ≤ 5 * (M : ℝ) ^ (-(1 / 3) : ℝ) :=
  particle_bound hC hM

/-- **Fixed number of points.** For `n, N ≥ 1`, the least constant for exactly `N` points exists
and lies between `bFixed n N` and `bFixed n N + 12/2^n`. -/
theorem fixed_particle_number {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt N c} Λ ∧
      0 ≤ Λ - bFixed n N ∧ Λ - bFixed n N ≤ 12 / 2 ^ n :=
  fixed_bound hn hN

end LiebOxfordConstant
