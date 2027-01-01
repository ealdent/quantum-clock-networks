import RadiationOrbit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
Separate one continuous momentum k from the others, whose total auxiliary
energy is B. Fubini and dominated convergence give one estimate for all
positive particle numbers together, even for correlated momenta. The proof
does not require symmetry, hence applies in particular to symmetric waves.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Radiation.Sectors

open Spectral Spectrum Flat Orbit

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
variable {B : α → ℝ}

/-- The nonlinear phase at total energy B+k factors through the exact
reduced rate e^(-B/2). A quantum spectator need not have sharp B. -/
theorem wave_factor (t s b k : ℝ) :
    wave t s (b+k) = wave t s b * wave (t * rate b) s k := by
  unfold wave
  rw [← phase_add]
  congr 1
  rw [show H (b+k) = H b + rate b * H k by linarith [energy_gap b k]]
  ring

lemma slice_decay (b : ℝ) (g : ℝ → ℂ) (hg : Integrable g dk)
    (t s : ℕ → ℝ) (ht : ∀ n : ℕ, (n:ℝ) < |t n|) :
    Tendsto (fun n => ∫ k, wave (t n) (s n) (b+k) * g k ∂dk) atTop (𝓝 0) := by
  have hI : Integrable ((Ioi (0:ℝ)).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L, hL⟩ := uniform_L1 hI ε hε
  have hb := rate_pos b
  obtain ⟨N, hN⟩ := exists_nat_gt (L / rate b)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hl : L < |t n * rate b| := by
    rw [abs_mul, abs_of_pos hb, ← div_lt_iff₀ hb]
    exact hN.trans ((show (N:ℝ) ≤ n by exact_mod_cast hn).trans_lt (ht n))
  have he : (∫ k, wave (t n) (s n) (b+k) * g k ∂dk) =
      wave (t n) (s n) b * amplitude ((Ioi (0:ℝ)).indicator g) (t n * rate b) (s n) := by
    unfold amplitude
    simp_rw [← indicator_mul_right, integral_indicator measurableSet_Ioi,
      wave_factor, mul_assoc]
    rw [integral_const_mul]
  rw [dist_zero_right, he, norm_mul, norm_wave, one_mul]
  exact hL _ hl _

def total (B : α → ℝ) (p : α × ℝ) : ℝ := B p.1 + p.2

lemma total_measurable (hB : Measurable B) : Measurable (total B) :=
  (hB.comp measurable_fst).add measurable_snd

/-- There is no uniform lower bound on the conditional rate when spectator
energy is unbounded. Domination by the absolute density suffices instead. -/
theorem product_decay (hB : Measurable B) (g : α × ℝ → ℂ)
    (hg : Integrable g (ν.prod dk)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ t : ℝ, L < |t| → ∀ s : ℝ,
      ‖∫ p, wave t s (total B p) * g p ∂ν.prod dk‖ < ε := by
  by_contra h
  push_neg at h
  choose t ht s hs using fun n : ℕ => h (n:ℝ)
  let F := fun n (p : α × ℝ) => wave (t n) (s n) (total B p) * g p
  have hF (n : ℕ) : Integrable (F n) (ν.prod dk) :=
    hg.bdd_mul ((wave_continuous (t n) (s n)).measurable.comp
      (total_measurable hB)).aestronglyMeasurable
      ⟨1, fun _ => (norm_wave _ _ _).le⟩
  have hi : Tendsto (fun n => ∫ x, ∫ k, F n (x,k) ∂dk ∂ν)
      atTop (𝓝 (∫ _ : α, (0:ℂ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ∫ k, ‖g (x,k)‖ ∂dk)
      (fun n => (hF n).integral_prod_left.aestronglyMeasurable)
      hg.integral_norm_prod_left ?_ ?_
    · intro n
      refine ae_of_all _ fun x => (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [F, norm_mul, norm_wave, one_mul]
    · filter_upwards [hg.prod_right_ae] with x hx
      exact slice_decay (B x) (fun k => g (x,k)) hx t s ht
  rw [integral_zero] at hi
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hi ε hε).exists
  rw [dist_zero_right, ← integral_prod _ (hF n)] at hn
  exact (hs n).not_gt hn

abbrev Space (ν : Measure α) := Lp ℂ 2 (ν.prod dk)

abbrev phy (hB : Measurable B) (t : ℝ) : Space ν ≃ₗᵢ[ℂ] Space ν :=
  U (H_measurable.comp (total_measurable hB)) t

abbrev aux (hB : Measurable B) (s : ℝ) : Space ν ≃ₗᵢ[ℂ] Space ν :=
  U (total_measurable hB) s

omit [SFinite ν] in
theorem pair_formula (hB : Measurable B) (ψ φ : Space ν) (t s : ℝ) :
    ⟪aux hB s ψ, phy hB t φ⟫_ℂ =
      ∫ p, wave t s (total B p) * ⟪ψ p, φ p⟫_ℂ ∂ν.prod dk := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [U_ae (total_measurable hB) s ψ,
    U_ae (H_measurable.comp (total_measurable hB)) t φ] with p hp hq
  simp only [aux, phy, hp, hq, Function.comp_apply, RCLike.inner_apply, map_mul,
    phase_conj, wave, sub_eq_add_neg, phase_add]
  ring

/-- Includes arbitrary correlated spectator distributions. -/
theorem all_energies (hB : Measurable B) (ψ φ : Space ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ t : ℝ, L < |t| → ∀ s : ℝ,
      ‖⟪aux hB s ψ, phy hB t φ⟫_ℂ‖ < ε := by
  simp_rw [pair_formula]
  exact product_decay hB _ (L2.integrable_inner ψ φ) hε

/-- Label n counts the remaining modes. The total particle number is n+1. -/
abbrev Rest := Σ n : ℕ, Fin n → ℝ

abbrev sectors : Measure Rest := Measure.sum fun n : ℕ =>
  (Measure.pi (fun _ : Fin n => dk)).map (Sigma.mk n)

def restEnergy (r : Rest) : ℝ := ∑ i, r.2 i

lemma measurable_restEnergy : Measurable restEnergy := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  apply MeasurableSpace.map_def.mpr
  exact (Finset.measurable_sum Finset.univ
    (fun i _ => measurable_pi_apply (X := fun _ : Fin n => ℝ) i)) hS

abbrev Excited := Space sectors
abbrev P (t : ℝ) : Excited ≃ₗᵢ[ℂ] Excited := phy measurable_restEnergy t
abbrev A (s : ℝ) : Excited ≃ₗᵢ[ℂ] Excited := aux measurable_restEnergy s

/-- Countable direct sum of all ordered positive-number momentum sectors.
The symmetric bosonic subspace uses the identical total-energy multipliers. -/
theorem all_positive_sectors (ψ φ : Excited) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ t : ℝ, L < |t| → ∀ s : ℝ,
      ‖⟪A s ψ, P t φ⟫_ℂ‖ < ε :=
  all_energies measurable_restEnergy ψ φ hε

/-- For a normalized state with vacuum amplitude c and positive-number part ψ,
the rank-one probability tends to the square of the vacuum *probability*.
The limit is uniform over every possible auxiliary time. -/
theorem vacuum_limit (c : ℂ) (ψ : Excited) (hn : ‖c‖^2 + ‖ψ‖^2 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ t : ℝ, L < |t| → ∀ s : ℝ,
      |‖conj c * c + ⟪A s ψ, P t ψ⟫_ℂ‖^2 - (‖c‖^2)^2| < ε := by
  obtain ⟨L, hL⟩ := all_positive_sectors ψ ψ (half_pos hε)
  refine ⟨L, fun t ht s => ?_⟩
  let z := ⟪A s ψ, P t ψ⟫_ℂ
  have hz : ‖z‖ ≤ ‖ψ‖^2 := by
    simpa only [LinearIsometryEquiv.norm_map, pow_two] using
      norm_inner_le_norm (𝕜 := ℂ) (A s ψ) (P t ψ)
  have hc : ‖conj c * c‖ = ‖c‖^2 := by rw [norm_mul, Complex.norm_conj, pow_two]
  have h1 : ‖conj c * c + z‖ ≤ 1 := (norm_add_le _ _).trans
    ((add_le_add hc.le hz).trans_eq hn)
  have h2 : |‖conj c * c + z‖ - ‖c‖^2| < ε / 2 := by
    rw [← hc]
    refine (abs_norm_sub_norm_le _ _).trans_lt ?_
    rw [add_sub_cancel_left]
    exact hL t ht s
  change |‖conj c * c + z‖^2 - (‖c‖^2)^2| < _
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (sq_nonneg _))]
  have hb : ‖conj c * c + z‖ + ‖c‖^2 ≤ 2 := by linarith [sq_nonneg ‖ψ‖]
  nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (‖conj c * c + z‖ - ‖c‖^2))]

/-- The vacuum summand is left fixed by both evolutions since H(0)=0.
This scalar is the overlap in the orthogonal sum of the vacuum and Excited. -/
def amplitudeWithVacuum (c : ℂ) (ψ : Excited) (t s : ℝ) : ℂ :=
  conj c * c + ⟪A s ψ, P t ψ⟫_ℂ

/-- A nonzero excited component rules out agreement in fidelity, even
approximately at a fixed nonzero t, with all choices of free time. -/
theorem gap_with_vacuum (c : ℂ) (ψ : Excited) (hn : ‖c‖^2 + ‖ψ‖^2 = 1)
    (hψ : ψ ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, ‖amplitudeWithVacuum c ψ t s‖^2 ≤ 1 - δ := by
  have hpos := norm_pos_iff.mpr hψ
  let u := (‖ψ‖ : ℂ)⁻¹ • ψ
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have he : (‖ψ‖ : ℂ) • u = ψ := by
    have hne : (‖ψ‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    unfold u
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  obtain ⟨δ, hδ, hgap⟩ := gap_from_late_bound
    (H_measurable.comp (total_measurable measurable_restEnergy))
    (total_measurable measurable_restEnergy) u hu
    (all_positive_sectors u u (by norm_num)) ht
  refine ⟨(‖ψ‖^2)^2 * δ, by positivity, fun s => ?_⟩
  have hf : ‖⟪A s ψ, P t ψ⟫_ℂ‖ = ‖ψ‖^2 * ‖⟪P t u, A s u⟫_ℂ‖ := by
    calc
      _ = ‖⟪P t ((‖ψ‖ : ℂ) • u), A s ((‖ψ‖ : ℂ) • u)⟫_ℂ‖ := by
        rw [he, norm_inner_symm]
      _ = _ := by
        rw [map_smul (P t) (‖ψ‖ : ℂ) u, map_smul (A s) (‖ψ‖ : ℂ) u,
          inner_smul_left, inner_smul_right, norm_mul,
          norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos, pow_two, mul_assoc]
  have hquad : ‖⟪A s ψ, P t ψ⟫_ℂ‖^2 ≤ (‖ψ‖^2)^2 * (1-δ) := by
    rw [hf, mul_pow]
    exact mul_le_mul_of_nonneg_left (hgap s) (sq_nonneg _)
  have hlin : ‖⟪A s ψ, P t ψ⟫_ℂ‖ ≤ ‖ψ‖^2 := by
    simpa only [LinearIsometryEquiv.norm_map, pow_two] using
      norm_inner_le_norm (𝕜 := ℂ) (A s ψ) (P t ψ)
  unfold amplitudeWithVacuum
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul, Complex.norm_conj, ← pow_two]
  have h1 := congrArg (fun r : ℝ => r^2) hn
  dsimp only at h1
  linarith only [h1, hquad, mul_le_mul_of_nonneg_left hlin (sq_nonneg ‖c‖)]

/-- Exactly two exceptions to strict separation: initial time, or pure vacuum.
Here agreement means there exists some s giving unit fidelity. -/
theorem perfect_match_iff (c : ℂ) (ψ : Excited) (hn : ‖c‖^2 + ‖ψ‖^2 = 1) (t : ℝ) :
    (∃ s : ℝ, ‖amplitudeWithVacuum c ψ t s‖^2 = 1) ↔ t = 0 ∨ ψ = 0 := by
  constructor
  · rintro ⟨s,hs⟩
    by_contra h
    obtain ⟨ht,hψ⟩ := not_or.mp h
    obtain ⟨δ,hδ,hgap⟩ := gap_with_vacuum c ψ hn hψ ht
    linarith [hgap s]
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      have hcast : (‖c‖ : ℂ)^2 + (‖ψ‖ : ℂ)^2 = 1 := by exact_mod_cast hn
      simp only [amplitudeWithVacuum, A, P, phy, aux, U_zero,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.conj_mul',
        hcast, norm_one, one_pow]
    · refine ⟨0, ?_⟩
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] at hn
      simp [amplitudeWithVacuum, ← pow_two, hn]

end Radiation.Sectors

#print axioms Radiation.Sectors.wave_factor
#print axioms Radiation.Sectors.slice_decay
#print axioms Radiation.Sectors.product_decay
#print axioms Radiation.Sectors.pair_formula
#print axioms Radiation.Sectors.all_positive_sectors
#print axioms Radiation.Sectors.vacuum_limit
#print axioms Radiation.Sectors.gap_with_vacuum
#print axioms Radiation.Sectors.perfect_match_iff
