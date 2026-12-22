import ProofAtlas.LiebOxford.Remainder
import ProofAtlas.LiebOxford.Register
import ProofAtlas.LiebOxford.FixedUniform
import ProofAtlas.LiebOxford.ParticleReduction
import ProofAtlas.LiebOxford.Partition
import ProofAtlas.LiebOxford.Realization
import ProofAtlas.LiebOxford.BallStep
import ProofAtlas.LiebOxford.Layer
import ProofAtlas.LiebOxford.Rounding
import ProofAtlas.LiebOxford.Witness
import ProofAtlas.LiebOxford.Transfer
import ProofAtlas.LiebOxford.Budget
import ProofAtlas.LiebOxford.Moments

/-! Fixed checkpoint statements. Each has a checked proof so that the challenge
itself also builds without introducing axioms or holes. -/

open MeasureTheory
namespace ProofAtlas.Checkpoints

theorem localization {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
    [IsFiniteMeasure μ] {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hn : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ μ)
    (hI : Integrable (fun x => ρ x ^ (4/3 : ℝ)) μ)
    (hv : μ.real Set.univ ≤ 4 * Real.pi / 3 * r^3) (hm : M ≤ ∫ x, ρ x ∂μ) :
    6 * (∫ x, ρ x ∂μ) / (5*r) ≤
      (∫ x, LiebOxford.budget M r (ρ x) ∂μ) - ∫ x, LiebOxford.budget M (r/2) (ρ x) ∂μ :=
  LiebOxford.budget_drop hM hr hn hρ hI hv hm

theorem momentEstimate {ι : Type*} [Fintype ι]
    {f : ι → ℚ} (hf : ∀ i, 0 ≤ f i) {u : ι} (hu : 0 < f u)
    {a q : ℕ} (ha : 1 < a) (hq : 0 < q)
    (hcard : Fintype.card ι ≤ 2 ^ q) (i : ι) :
    f i * (1 - 1 / a) ≤ LiebOxford.moment f (a * q) :=
  LiebOxford.score_loss hf hu ha hq hcard i

theorem transfer {E ι κ : Type*} [MetricSpace E]
    (s : Finset ι) (t : Finset κ) (x : ι → E) (y : κ → E)
    (hs : 1 < s.card) (h : 3 * t.card < s.card) (hx : Set.InjOn x s) :
    ∃ i ∈ s, (∀ k ∈ t, x i ≠ y k) ∧
      ∑ k ∈ t, (dist (x i) (y k))⁻¹ < ∑ j ∈ s, (dist (x i) (x j))⁻¹ :=
  LiebOxford.Transfer.exists_improving_move s t x y hs h hx

open LiebOxford in
theorem arrayWitness (n : ℕ) : ∃ w, b n < (level n).score w ∧
    (2 + b n) * ((level n).K : ℚ)^2 / (level n).paddingRadius w <
      (level n).G w - b n * (level n).Hhat w :=
  b_witness n

open scoped ENNReal NNReal

open LiebOxford.Transfer in
theorem particleCap {E : Type*} [MetricSpace E] {n : ℕ}
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure (Config E n)) [IsProbabilityMeasure μ]
    (M : ℕ) (hM : 0 < M) (hmean : (∫⁻ z, (z.1.card : ℝ≥0∞) ∂μ) ≤ M) :
    ∃ ν, Reduction (3 * M) μ ν :=
  support_reduction μ M hM hmean

open Filter Topology

open LiebOxford in
theorem kernelSplit {r : ℝ} (hr : 0 < r) (x : Point) :
    coulomb 0 x = (∫⁻ u in Set.Ioc (0:ℝ) 1,
        ENNReal.ofReal (weight u) * ENNReal.ofReal (overlap (r*u) ‖x‖) * coulomb 0 x) +
      smeared r x :=
  split_coulomb hr x

open LiebOxford in
theorem kernelLayers (x y : Point) :
    coulomb x y = ∫⁻ p, layerFactor p * layerTest p x * layerTest p y ∂layerMeasure :=
  coulomb_factor x y

open LiebOxford in
theorem rounding (n : ℕ) {C : Type*} [Fintype C] (p : C → (level n).Row → ℝ)
    (hp : ∀ c i, 0 ≤ p c i) (hprob : ∀ c, (∑ i, p c i) = 1)
    (hm : (∑ c, ∑ i, (level n).meanCount (p c) i) ≤ ((level n).t : ℝ)^3) :
    ∃ w : C → (level n).Word,
      (∑ c, (level n).H (w c)) ≤ ∑ c, (level n).rowH (p c) ∧
      (∑ c, (level n).rowG (p c)) ≤ (∑ c, ((level n).G (w c) : ℝ)) + 1 / (2 * (level n).t) :=
  round_level_family n p hp hprob hm

open LiebOxford in
theorem particleWitness (n : ℕ) :
    ∃ L : Law (3 * 2^(3*n)), L.indirectEnergy < -(b n : ℝ) * (densityMoment L.ρ).toReal :=
  fixed_particle_witness n

open LiebOxford in
theorem snapping {N : ℕ} {C : Type*} [Fintype C] {D : Set Point}
    (n : ℕ) (L : Law N) (hD : MeasurableSet D)
    (hmass : (volume.withDensity L.ρ) D ≤ ((level n).t : ℝ≥0∞)^3)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1)
    (z : C → Point) (hdis : Pairwise (Function.onFun Disjoint fun c => (level n).box (z c))) :
    ∃ w : C → (level n).Word, (∑ c, (level n).H (w c)) ≤ 1 ∧
      (∑ c, Grid.localF L (D ∩ (level n).box (z c))) ≤
        (∑ c, ((level n).G (w c) : ℝ)) + 9 / (2 * (level n).t) :=
  snap_and_round n L hD hmass hI z hdis

open LiebOxford in
theorem boundedEncoding {N : ℕ} {D : Set Point} (n : ℕ) (L : Law N) (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) (hmass : (volume.withDensity L.ρ) D ≤ ((level n).t : ℝ≥0∞)^3)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1) :
    ∃ m : ℕ, ∃ w : Fin m → (level n).Word, (∑ c, (level n).H (w c)) ≤ 1 ∧
      Grid.localF L D ≤ (∑ c, ((level n).G (w c) : ℝ)) + 11 / (2 * (level n).t) :=
  encode_bounded_piece n L hD hb hmass hI

open LiebOxford LiebOxford.Local in
theorem ballStep {N : ℕ} {A : Set Point} {r : ℝ}
    (L : Law N) (hA : MeasurableSet A) (hr : 0 < r) :
    Integrable (fun p => Grid.localF L (A ∩ child r p)) (cover r) ∧
    Grid.localF L A ≤ (∫ p, Grid.localF L (A ∩ child r p) ∂cover r) +
      6 * (∫ x in A, (L.ρ x).toReal) / (5*r) :=
  ball_localization L hA hr

open LiebOxford in
theorem liebOxford :
    IsLeast {c : ℝ | ∀ n : ℕ, 0 < n →
      ∀ P : Measure (Fin n → EuclideanSpace ℝ (Fin 3)), IsProbabilityMeasure P →
      (∀ σ : Equiv.Perm (Fin n), P.map (fun z => z ∘ σ) = P) →
      let μ := ∑ i : Fin n, P.map (fun z => z i)
      let ρ := μ.rnDeriv volume
      let W := ∫⁻ z, ∑ i, ∑ j, if i < j then (edist (z i) (z j))⁻¹ else 0 ∂P
      let D := (∫⁻ x, ∫⁻ y, ρ x * ρ y * (edist x y)⁻¹) / 2
      let I := ∫⁻ x, ρ x ^ (4/3 : ℝ)
      μ ≪ volume → W ≠ ∞ → D ≠ ∞ → I ≠ ∞ →
        -c * I.toReal ≤ W.toReal - D.toReal}
      ((b 1 : ℝ) + ∑' n : ℕ, ((b (n+2) : ℝ) - b (n+1))) :=
  sharp_lieb_oxford

open LiebOxford in
theorem effectiveSeries :
    IsLeast {c | ValidConstant c} sharp ∧
    (∀ n : ℕ, 1 ≤ n → ∃ Λ : ℝ,
      IsLeast {c | ValidAt (3 * 2^(3*n)) c} Λ ∧
      (b n : ℝ) < Λ ∧ Λ ≤ sharp ∧ sharp ≤ (b n : ℝ) + 12 / 2^n ∧
      (level n).K = 3 * 2^(3*n) ∧
      (level n).witnessLaw.indirectEnergy <
        -(b n : ℝ) * (densityMoment (level n).witnessLaw.ρ).toReal) ∧
    Summable (fun n : ℕ => |(b (n+2) : ℝ) - b (n+1)|) ∧
    sharp = (b 1 : ℝ) + (∑' n : ℕ, ((b (n+2) : ℝ) - b (n+1))) ∧
    (∀ p : ℕ, 0 < sharp - (b (p+4) : ℝ) ∧ sharp - (b (p+4) : ℝ) < 1 / (2:ℝ)^p) ∧
    (∀ c : ℝ, c < sharp → ∃ n : ℕ, 1 ≤ n ∧ (level n).witnessLaw.indirectEnergy <
      -c * (densityMoment (level n).witnessLaw.ρ).toReal) :=
  theorem_1_1

open LiebOxford in
theorem particleReduction (M : ℕ) (hM : 1 ≤ M) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3*M) c} Λ ∧
      0 ≤ sharp - Λ ∧ sharp - Λ ≤ 5 * (M:ℝ) ^ (-(1/3:ℝ)) :=
  theorem_1_2 M hM

open LiebOxford in
theorem fixedNumber (n N : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt N c} Λ ∧
      0 ≤ Λ - (bFixed n N : ℝ) ∧ Λ - (bFixed n N : ℝ) ≤ 12 / 2^n :=
  uniform_fixed n N hn hN

open LiebOxford in
theorem remainder (n : ℕ) (hn : 1 ≤ n) :
    0 < sharp - (b n : ℝ) ∧ sharp - (b n : ℝ) ≤ (23/2) / 2^n :=
  sharp_remainder n hn

open LiebOxford in
theorem scanError (p : ℕ) :
    0 ≤ sharp - ((level (p+4)).enumerate : ℝ) ∧
      sharp - ((level (p+4)).enumerate : ℝ) < 1 / (2 : ℝ)^p :=
  enumerate_error p

open LiebOxford in
theorem scanRegisters (n : ℕ) (hn : 1 ≤ n) {m : ℕ} {best : ℚ}
    (hr : (level n).Running m best) :
    m.size ≤ 70 * 9 * 2^16 * n * (level n).t^66 + 1 ∧
    best.num.natAbs ≤ 2^scoreBits (2^n) ∧ best.den ≤ 2^scoreBits (2^n) :=
  running_size n hn hr

end ProofAtlas.Checkpoints
