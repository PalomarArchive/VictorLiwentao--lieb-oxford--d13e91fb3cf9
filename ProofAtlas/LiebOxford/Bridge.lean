module

public import ProofAtlas.LiebOxford.Statement
public import ProofAtlas.LiebOxford.FixedUniform
public import ProofAtlas.LiebOxford.ParticleReduction

/-!
# From the library to the statements of `Challenge.lean`

The statements in `Challenge.lean` use only the definitions of `Statement`. Here we prove that
these definitions agree with the ones in `Formula`, `Problem`, `Original` and `FixedArrays`, and
derive the six theorems.
-/

public noncomputable section

namespace LiebOxfordConstant

open MeasureTheory
open scoped ENNReal


variable {N n : ℕ}

/-! ### Laws -/

/-- An admissible law is a law of the library with the Radon–Nikodym density. -/
def Admissible.law {P : Measure (Fin N → Point)} (h : Admissible P) :
    ProofAtlas.LiebOxford.Law N where
  P := P
  prob := h.probability
  symmetric := h.symmetric
  ρ := density P
  measurable := Measure.measurable_rnDeriv _ _
  intensity A hA := by
    let _ := h.probability
    have : IsFiniteMeasure (intensity P) :=
      inferInstanceAs (IsFiniteMeasure (ProofAtlas.LiebOxford.intensityMeasure P))
    rw [density, Measure.withDensity_rnDeriv_eq _ _ h.absolutelyContinuous]
    exact ProofAtlas.LiebOxford.intensityMeasure_apply P hA
  direct_finite := h.direct_finite
  pair_finite := h.pair_finite
  moment_finite := h.integral_finite

theorem density_law (L : ProofAtlas.LiebOxford.Law N) : density L.P =ᵐ[volume] L.ρ :=
  L.density_eq

theorem directEnergy_law (L : ProofAtlas.LiebOxford.Law N) :
    directEnergy L.P = ProofAtlas.LiebOxford.directEnergy L.ρ :=
  ProofAtlas.LiebOxford.direct_congr (density_law L)

theorem densityIntegral_law (L : ProofAtlas.LiebOxford.Law N) :
    densityIntegral L.P = ProofAtlas.LiebOxford.densityMoment L.ρ :=
  ProofAtlas.LiebOxford.moment_congr (density_law L)

theorem indirectEnergy_law (L : ProofAtlas.LiebOxford.Law N) :
    indirectEnergy L.P = L.indirectEnergy := by
  rw [indirectEnergy, directEnergy_law]
  rfl

theorem admissible_law (L : ProofAtlas.LiebOxford.Law N) : Admissible L.P where
  probability := L.prob
  symmetric := L.symmetric
  absolutelyContinuous := by
    rw [show intensity L.P = volume.withDensity L.ρ from L.intensity_eq]
    exact withDensity_absolutelyContinuous _ _
  pair_finite := L.pair_finite
  direct_finite := directEnergy_law L ▸ L.direct_finite
  integral_finite := densityIntegral_law L ▸ L.moment_finite

theorem validAt_iff (c : ℝ) : ValidAt N c ↔ ProofAtlas.LiebOxford.ValidAt N c := by
  constructor
  · intro h L
    have := h L.P (admissible_law L)
    rwa [densityIntegral_law, indirectEnergy_law] at this
  · exact fun h _ hP => h hP.law

theorem valid_iff (c : ℝ) : Valid c ↔ ProofAtlas.LiebOxford.ValidConstant c :=
  forall₂_congr fun _ _ => validAt_iff c

theorem validAt_set : {c | ValidAt N c} = {c | ProofAtlas.LiebOxford.ValidAt N c} :=
  Set.ext validAt_iff

theorem valid_set : {c | Valid c} = {c | ProofAtlas.LiebOxford.ValidConstant c} :=
  Set.ext valid_iff

theorem eq_sharp {C : ℝ} (hC : IsLeast {c | Valid c} C) : C = ProofAtlas.LiebOxford.sharp := by
  rw [valid_set] at hC
  exact hC.unique ProofAtlas.LiebOxford.sharp_least

/-! ### Finite sums -/

theorem slotKernel_eq (x y : Option (Cell n)) :
    slotKernel x y = (ProofAtlas.LiebOxford.level n).pair x y := by
  cases x <;> cases y <;> rfl

theorem energy_eq (w : Table n) : energy w = (ProofAtlas.LiebOxford.level n).G w := by
  have h : (∑ a, ∑ u, ∑ v, if u < v then slotKernel (w a u) (w a v) else 0) =
      (ProofAtlas.LiebOxford.level n).pairSum w :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => by rw [slotKernel_eq]; rfl
  rw [energy, h]
  rfl

theorem densitySum_eq (w : Table n) :
    densitySum w = (ProofAtlas.LiebOxford.level n).Hhat w := rfl

theorem score_eq (w : Table n) : score w = (ProofAtlas.LiebOxford.level n).score w := by
  rw [score, energy_eq, densitySum_eq]
  rfl

theorem exponent_eq : exponent n = (ProofAtlas.LiebOxford.level n).exponent := rfl

theorem power_sum (n p : ℕ) : ∑ w : Table n, score w ^ p =
    ∑ w : (ProofAtlas.LiebOxford.level n).Word, (ProofAtlas.LiebOxford.level n).score w ^ p :=
  Finset.sum_congr rfl fun w _ => by rw [score_eq]

theorem b_eq (n : ℕ) : b n = ProofAtlas.LiebOxford.b n := by
  rw [b, power_sum, power_sum, exponent_eq]
  rfl

theorem sparse_sum (n N p : ℕ) : ∑ w : SparseTable n N, score w.1 ^ p =
    ∑ w : (ProofAtlas.LiebOxford.level n).Restricted N,
      (ProofAtlas.LiebOxford.level n).restrictedScore w ^ p :=
  Finset.sum_congr rfl fun w _ => by rw [score_eq]; rfl

theorem bFixed_eq (n N : ℕ) : bFixed n N = ProofAtlas.LiebOxford.bFixed n N := by
  rw [bFixed, b_eq, sparse_sum, sparse_sum, exponent_eq]
  rfl

/-! ### The six theorems -/

theorem constant_series :
    IsLeast {c | Valid c} ((b 1 : ℝ) + ∑' n : ℕ, ((b (n + 2) : ℝ) - b (n + 1))) ∧
      Summable fun n : ℕ => |(b (n + 2) : ℝ) - b (n + 1)| := by
  have h := ProofAtlas.LiebOxford.sharp_series
  simp only [b_eq, valid_set, ← h.2]
  exact ⟨ProofAtlas.LiebOxford.sharp_least, h.1⟩

theorem level_bound {C : ℝ} (hC : IsLeast {c | Valid c} C) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3 * 2 ^ (3 * n)) c} Λ ∧
      (b n : ℝ) < Λ ∧ Λ ≤ C ∧ C ≤ (b n : ℝ) + 12 / 2 ^ n := by
  rw [eq_sharp hC, validAt_set, b_eq]
  exact ProofAtlas.LiebOxford.sandwich n hn

theorem level_witness (n : ℕ) :
    ∃ P : Measure (Fin (3 * 2 ^ (3 * n)) → Point), Admissible P ∧
      indirectEnergy P < -(b n : ℝ) * (densityIntegral P).toReal := by
  obtain ⟨L, hL⟩ := ProofAtlas.LiebOxford.fixed_particle_witness n
  refine ⟨L.P, admissible_law L, ?_⟩
  rw [indirectEnergy_law, densityIntegral_law, b_eq]
  exact hL

theorem series_error {C : ℝ} (hC : IsLeast {c | Valid c} C) (p : ℕ) :
    0 < C - b (p + 4) ∧ C - b (p + 4) < 1 / 2 ^ p := by
  rw [eq_sharp hC, b_eq]
  exact ProofAtlas.LiebOxford.truncation_error p

theorem particle_bound {C : ℝ} (hC : IsLeast {c | Valid c} C) {M : ℕ} (hM : 1 ≤ M) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3 * M) c} Λ ∧
      0 ≤ C - Λ ∧ C - Λ ≤ 5 * (M : ℝ) ^ (-(1 / 3) : ℝ) := by
  rw [eq_sharp hC, validAt_set]
  exact ProofAtlas.LiebOxford.theorem_1_2 M hM

theorem fixed_bound {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt N c} Λ ∧
      0 ≤ Λ - bFixed n N ∧ Λ - bFixed n N ≤ 12 / 2 ^ n := by
  rw [validAt_set, bFixed_eq]
  exact ProofAtlas.LiebOxford.uniform_fixed n N hn hN

end LiebOxfordConstant
