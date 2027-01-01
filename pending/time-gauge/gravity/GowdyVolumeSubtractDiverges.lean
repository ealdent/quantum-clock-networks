import GowdyVolumeSubtractNearby

/-! # Instability under refinement after arbitrary admissible subtraction

The subtractions, spectral parameters, states and signed scales can all
vary with the regulator. Every normalized sequence has asymptotically
indistinguishable normalized perturbations whose full residual diverges.
This does not rule out special sequences of bounded residual.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open VolumeRotor VolumeGraph Filter
open scoped Topology
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 3000

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {δ hbar b : ι → ℝ}

private theorem eventual_large (h : Refines l N m δ hbar b) :
    ∀ᶠ i in l, 2 ≤ N i ∧ 5 ≤ m i ∧ 0 < δ i ∧ 2 * δ i ≤ |hbar i| := by
  obtain ⟨u,hu,hh⟩ := h.quantum
  obtain ⟨w,hw,he⟩ := h.span
  filter_upwards [h.sites.eventually (eventually_ge_atTop 2),hh,he,
    h.mesh.eventually_lt_const (by positivity : 0 < w/5),
    h.mesh.eventually_lt_const (by positivity : 0 < u/2)] with i hn hq hs h₁ h₂
  have hd := pos_of_mul_pos_right (hw.trans_le hs) (Nat.cast_nonneg _)
  refine ⟨hn,?_,hd,by linarith only [hq,h₂]⟩
  have hv : (5:ℝ) ≤ m i := (mul_le_mul_iff_left₀ hd).mp (by linarith only [hs,h₁])
  exact_mod_cast hv

private theorem scale_estimate {n : ℕ} {r h : ℝ}
    (hn : 2 ≤ n) (hr : 0 < r) (hh : 2*r ≤ |h|) :
    Real.sqrt (n:ℝ)/2 ≤ (n:ℝ)⁻¹/2 * (Real.sqrt (n:ℝ) * rate n r h) := by
  have hu : 1 ≤ |h/(2*r)| := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*r)]
    exact (one_le_div (by positivity)).mpr hh
  have hp : 1 ≤ (h/(2*r))^2 := by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one hu 2
  have hne : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rate,show (n:ℝ)⁻¹/2 * (Real.sqrt (n:ℝ) * ((n:ℝ)*(h/(2*r))^2)) =
    (Real.sqrt (n:ℝ)/2) * (h/(2*r))^2 by field_simp]
  exact le_mul_of_one_le_right (by positivity) hp

variable [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] (η : ι → ℝ)
local notation "A" => fun i => lattice (N i) (m i) (δ i) (η i) (hbar i)

theorem nearby_diverges (h : Refines l N m δ hbar b) {K : ℝ} (hK : 0 < K)
    {k : ι → ℝ} (hk : ∀ᶠ i in l, k i ≠ 0 ∧ |k i| ≤ K)
    (d : ∀ i, Cut (physical (A i))) (z : ι → ℂ)
    (x : ∀ i, fixed (A i)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ y : ∀ i, fixed (A i), (∀ i, ‖y i‖ = 1) ∧
      Tendsto (fun i => ‖y i - x i‖) l (𝓝 0) ∧
      Tendsto (fun i => ‖full (d i).model (k i) (b i) (y i) - z i • y i‖) l atTop := by
  let Good (i : ι) := (2 ≤ N i ∧ 5 ≤ m i ∧ 0 < δ i ∧ 2 * δ i ≤ |hbar i|) ∧
    (k i ≠ 0 ∧ |k i| ≤ K)
  have hg : ∀ᶠ i in l, Good i := (eventual_large h).and hk
  have he (i : ι) : ∃ y : fixed (A i), ‖y‖ = 1 ∧ ‖y - x i‖ ≤ 2 * (N i:ℝ)⁻¹ ∧
      (Good i → Real.sqrt (N i:ℝ)/2 ≤ K * ‖full (d i).model (k i) (b i) y - z i • y‖) := by
    by_cases hi : Good i
    · obtain ⟨⟨hn,hm,hr,hv⟩,hp,hb⟩ := hi
      have ho : (1:ℝ) < N i := by exact_mod_cast (show 1 < N i by omega)
      have hε : 0 < (N i:ℝ)⁻¹ := inv_pos.mpr (by linarith only [ho])
      obtain ⟨y,hy,hl,hs⟩ := counterterm_nearby (N := N i) (m := m i) (δ i) (η i) (hbar i)
        hm (d i) hp (b i) (z i) (x := x i) (hx i) hε (inv_lt_one_of_one_lt₀ ho)
      exact ⟨y,hy,hl,fun _ => (scale_estimate hn hr hv).trans
        (hs.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))⟩
    exact ⟨x i,hx i,by rw [sub_self,norm_zero]; positivity,fun hi' => (hi hi').elim⟩
  choose y hy hl hs using he
  have hn : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.sites
  refine ⟨y,hy,?_,?_⟩
  · have hv := (tendsto_const_nhds (x := (2:ℝ))).mul hn.inv_tendsto_atTop
    rw [mul_zero] at hv
    exact squeeze_zero (fun _ => norm_nonneg _) hl hv
  refine tendsto_atTop.mpr fun D => ?_
  filter_upwards [hg,hn.eventually (eventually_ge_atTop ((K*D*2)^2))] with i hi hd
  have hu := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (Real.le_sqrt_of_sq_le hd)
  exact (mul_le_mul_iff_right₀ hK).mp (hu.trans (hs i hi))

#print axioms nearby_diverges

end ADM.Gowdy.VolumeSubtract
