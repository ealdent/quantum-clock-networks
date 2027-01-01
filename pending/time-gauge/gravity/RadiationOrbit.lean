import RadiationUnitary
import RadiationL1

/-!
A separation theorem on the *actual* one-particle Hilbert space, rather than
a finite set of monochromatic rays. It rules out even approximate agreement
at a fixed nonzero physical time, uniformly over free times.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Radiation.Orbit

open Spectral Spectrum

abbrev dk := (volume : Measure ℝ).restrict (Ioi 0)
abbrev Space := Lp ℂ 2 dk

lemma H_measurable : Measurable H := (show Continuous H by unfold H; fun_prop).measurable

/-- The physical and free propagators act on a common Hilbert space. -/
abbrev P (t : ℝ) : Space ≃ₗᵢ[ℂ] Space := U H_measurable t
abbrev A (s : ℝ) : Space ≃ₗᵢ[ℂ] Space := U (measurable_id : Measurable (id : ℝ → ℝ)) s

theorem continuous_P (ψ : Space) : Continuous fun t => P t ψ := U_continuous _ _
theorem continuous_A (ψ : Space) : Continuous fun s => A s ψ := U_continuous _ _

def cross (ψ φ : Space) : ℝ → ℂ := (Ioi (0:ℝ)).indicator fun k => ⟪ψ k, φ k⟫_ℂ

theorem cross_integrable (ψ φ : Space) : Integrable (cross ψ φ) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (L2.integrable_inner ψ φ)

theorem cross_formula (ψ φ : Space) (t s : ℝ) :
    ⟪A s ψ, P t φ⟫_ℂ = amplitude (cross ψ φ) t s := by
  rw [L2.inner_def]
  unfold amplitude cross
  simp_rw [← indicator_mul_right]
  rw [integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [U_ae (measurable_id : Measurable (id : ℝ → ℝ)) s ψ,
    U_ae H_measurable t φ] with k hk hl
  simp only [A, P, hk, hl, id_eq, RCLike.inner_apply, map_mul, phase_conj,
    Flat.wave, sub_eq_add_neg, phase_add]
  ring

/-- Any *two* fixed packets, no energy or regularity condition, no restriction on s. -/
theorem uniform_overlap (ψ φ : Space) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ t : ℝ, L < |t| → ∀ s : ℝ, ‖⟪A s ψ, P t φ⟫_ℂ‖ < ε := by
  simp_rw [cross_formula]
  exact uniform_L1 (cross_integrable ψ φ) ε hε

/-- A fixed rank-one test at each physical reading accepts the target with certainty.
Its probability against *any* auxiliary reading tends uniformly to zero. -/
theorem late_test (ψ : Space) (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ t : ℝ, L < |t| →
      ‖⟪P t ψ, P t ψ⟫_ℂ‖ ^ 2 = 1 ∧ ∀ s : ℝ, ‖⟪P t ψ, A s ψ⟫_ℂ‖ ^ 2 < ε := by
  obtain ⟨L, hL⟩ := uniform_overlap ψ ψ (Real.sqrt_pos.mpr hε)
  refine ⟨L, fun t ht => ⟨?_, fun s => ?_⟩⟩
  · simp [inner_self_eq_norm_sq_to_K, hψ]
  · rw [norm_inner_symm]
    exact (Real.lt_sqrt (norm_nonneg _)).mp (hL t ht s)

section Repetitions

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- An error at a common time pair grows by at most n under n repetitions.
The scalar z is allowed to be any contraction, including a global phase. -/
theorem repeat_bound (hphys : Measurable f) (hfree : Measurable g)
    (ψ : Lp ℂ 2 μ) (t s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖U hphys (n*t) ψ - z ^ n • U hfree (n*s) ψ‖ ≤ n * ‖U hphys t ψ - z • U hfree s ψ‖ := by
  induction n with
  | zero =>
    simp [U_zero]
  | succ n ih =>
    have hp : U hphys ((n.succ:ℝ)*t) ψ = U hphys t (U hphys (n*t) ψ) := by
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact U_add _ _ _ _
    have ha : U hfree ((n.succ:ℝ)*s) ψ = U hfree (n*s) (U hfree s ψ) := by
      rw [Nat.cast_succ, add_mul, one_mul]
      exact U_add _ _ _ _
    rw [hp, ha, Nat.cast_succ, add_mul, one_mul]
    let middle := U hphys t (z^n • U hfree (n*s) ψ)
    have h1 : ‖U hphys t (U hphys (n*t) ψ) - middle‖ ≤ n * ‖U hphys t ψ - z • U hfree s ψ‖ := by
      unfold middle
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact ih
    have h2 : ‖middle - z ^ (n+1) • U hfree (n*s) (U hfree s ψ)‖ ≤ ‖U hphys t ψ - z • U hfree s ψ‖ := by
      have he : middle - z ^ (n+1) • U hfree (n*s) (U hfree s ψ) =
          z ^ n • U hfree (n*s) (U hphys t ψ - z • U hfree s ψ) := by
        unfold middle
        rw [map_smul, show U hphys t (U hfree (n*s) ψ) = U hfree (n*s) (U hphys t ψ) from U_commute _ _ _ _ _,
          pow_succ, mul_smul, map_sub, map_smul, smul_sub]
      rw [he, norm_smul, LinearIsometryEquiv.norm_map, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    rw [← sub_add_sub_cancel (U hphys t (U hphys (n*t) ψ)) middle (z ^ n.succ • U hfree (n*s) (U hfree s ψ))]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma residual_sq (u v : Lp ℂ 2 μ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖v - ⟪u, v⟫_ℂ • u‖ ^ 2 = 1 - ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_smul, hu, hv, inner_smul_left,
    Complex.conj_mul', ← Complex.ofReal_pow]
  change (‖⟪u, v⟫_ℂ‖ * 1)^2 - 2 * (‖⟪u, v⟫_ℂ‖^2) + 1^2 = _
  ring

lemma residual_lower (u v : Lp ℂ 2 μ) (hv : ‖v‖ = 1) (huv : ‖⟪u, v⟫_ℂ‖ < 1 / 2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 / 2 ≤ ‖v - z • u‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (v - z • u) v
  rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hv, mul_one] at h
  have hd := (norm_sub_norm_le _ _).trans h
  simp only [RCLike.ofReal_one, one_pow, norm_one, norm_mul, Complex.norm_conj] at hd
  have hi := mul_le_of_le_one_left (norm_nonneg ⟪u,v⟫_ℂ) hz
  linarith

/-- At every nonzero t there is a packet-dependent *positive gap* to the entire
auxiliary orbit, even if s is chosen without a linearity or continuity restriction. -/
theorem gap_from_late_bound (hphys : Measurable f) (hfree : Measurable g)
    (ψ : Lp ℂ 2 μ) (hψ : ‖ψ‖ = 1)
    (hdec : ∃ L : ℝ, ∀ t : ℝ, L < |t| → ∀ s : ℝ,
      ‖⟪U hfree s ψ, U hphys t ψ⟫_ℂ‖ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, ‖⟪U hphys t ψ, U hfree s ψ⟫_ℂ‖ ^ 2 ≤ 1 - δ := by
  obtain ⟨L, hL⟩ := hdec
  obtain ⟨n, hn⟩ := exists_nat_gt (max (L / |t|) 0)
  obtain ⟨hn', hn0⟩ := max_lt_iff.mp hn
  have hlarge : L < |(n:ℝ) * t| := by
    rw [abs_mul, Nat.abs_cast]
    exact (div_lt_iff₀ (abs_pos.mpr ht)).mp hn'
  refine ⟨((1/2) / (n:ℝ)) ^ 2, by positivity, fun s => ?_⟩
  have hu : ‖U hfree s ψ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hψ]
  have hv : ‖U hphys t ψ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hψ]
  have hz : ‖⟪U hfree s ψ, U hphys t ψ⟫_ℂ‖ ≤ 1 := by
    simpa only [hu,hv,mul_one] using norm_inner_le_norm (𝕜 := ℂ) (U hfree s ψ) (U hphys t ψ)
  have hmul := (residual_lower (U hfree (n*s) ψ) (U hphys (n*t) ψ)
    (by rw [LinearIsometryEquiv.norm_map, hψ]) (hL _ hlarge _)
    (show ‖⟪U hfree s ψ, U hphys t ψ⟫_ℂ ^ n‖ ≤ 1 by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)).trans
    (repeat_bound hphys hfree ψ t s hz n)
  rw [mul_comm] at hmul
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1/2) / (n:ℝ))
    ((div_le_iff₀ hn0).mpr hmul) 2
  rw [residual_sq _ _ hu hv] at hsq
  rw [norm_inner_symm]
  linarith

end Repetitions

/-- The strict gap for the one-particle sector, with the late bound discharged. -/
theorem gap_at_every_time (ψ : Space) (hψ : ‖ψ‖ = 1) {t : ℝ} (ht : t ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, ‖⟪P t ψ, A s ψ⟫_ℂ‖ ^ 2 ≤ 1 - δ :=
  gap_from_late_bound H_measurable measurable_id ψ hψ
    (uniform_overlap ψ ψ (by norm_num)) ht

theorem no_ray_match (ψ : Space) (hψ : ‖ψ‖ = 1) {t : ℝ} (ht : t ≠ 0)
    (s : ℝ) (z : ℂ) : P t ψ ≠ z • A s ψ := by
  obtain ⟨δ, hδ, hs⟩ := gap_at_every_time ψ hψ ht
  intro he
  have hz := congrArg norm he
  rw [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hψ, mul_one] at hz
  specialize hs s
  rw [he, inner_smul_left, norm_mul, Complex.norm_conj, ← hz,
    inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, hψ] at hs
  simp only [RCLike.ofReal_one, one_pow, norm_one, mul_one] at hs
  linarith

end Radiation.Orbit

#print axioms Radiation.Orbit.continuous_P
#print axioms Radiation.Orbit.continuous_A
#print axioms Radiation.Orbit.cross_formula
#print axioms Radiation.Orbit.uniform_overlap
#print axioms Radiation.Orbit.late_test
#print axioms Radiation.Orbit.repeat_bound
#print axioms Radiation.Orbit.gap_at_every_time
#print axioms Radiation.Orbit.no_ray_match
