import TorusCanonicalShearGateUniform

/-! # The response curve of one fixed on-chart reader -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}


/-- Channel one. This is a signed, linear-order meter about zero. -/
def click (ν d : ℝ) := (1+Real.sin (2*(ν*d)))/2

theorem gain_click (ν d : ℝ) : ‖gain 1 (angle ν d)‖^2 = click ν d := by
  rw [gain_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have e := Real.cos_two_mul (angle ν d)
  rw [show 2 * angle ν d = 2*(ν*d) + Real.pi/2 by unfold angle; ring,
    Real.cos_add_pi_div_two] at e
  unfold click
  linarith only [e,Real.sin_sq_add_cos_sq (angle ν d)]

theorem predict_click (i : Site) (ν d e : ℝ) (x y : ℂ) :
    ‖predict i ν d e x y 1‖^2 = ‖x‖^2*click ν d + ‖y‖^2*click ν e := by
  rw [predict,size,norm_mul,norm_mul,mul_pow,mul_pow,gain_click,gain_click]
  ring

theorem response_le {d e : ℝ} (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (h : d ≤ e) :
    (7/8)*(e-d) ≤ click 1 e - click 1 d := by
  have hl (x : ℝ) (hx : x ∈ interior (Icc (-(1/2)) (1/2))) :
      (7/8:ℝ) ≤ deriv Real.sin x := by
    rw [(Real.hasDerivAt_sin x).deriv]
    have hh : |x| ≤ 1/2 := abs_le.mpr (show x ∈ Icc (-(1/2)) (1/2) from interior_subset hx)
    have hh' := pow_le_pow_left₀ (abs_nonneg x) hh 2
    rw [sq_abs] at hh'
    linarith only [hh',Real.one_sub_sq_div_two_le_cos (x:=x)]
  have hh := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn hl
    (2*d) (abs_le.mp (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith only [hd]))
    (2*e) (abs_le.mp (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith only [he]))
    (by linarith only [h])
  simp only [click,one_mul]
  linarith only [hh]

theorem response_gap {d e : ℝ} (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) :
    (7/8)*|d-e| ≤ |click 1 d - click 1 e| := by
  rcases le_total e d with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (response_le he hd h).trans (le_abs_self _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (click 1 d)]
  exact (response_le hd he h).trans (le_abs_self _)

theorem squared_error {x y : ↥neutral} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |‖x‖^2 - ‖y‖^2| ≤ 2 * ‖x-y‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le x y) (abs_nonneg _) (by norm_num)


variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (i : Site)

include q₁ q₂ hb in
theorem signal {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ min T₁ T₂ →
      ∀ ν : ℝ, |ν| ≤ K → ∀ x y : ℂ, ‖x‖^2 + ‖y‖^2 = 1 → ∀ k : Site,
      |ev (run w β ρ j i p₁ p₂ h t (input i x y)) (effect k (coupler a ρ j h ν) 1) -
       (‖x‖^2*click ν (Readout.pointer u a γ₁ j t) +
        ‖y‖^2*click ν (Readout.pointer u a γ₂ j t))| < δ := by
  filter_upwards [uniform q₁ q₂ w hb β ρ i hK (half_pos hδ)] with h hu t ht ν hν x y hxy k
  let F := run w β ρ j i p₁ p₂ h t
  have hh := hu t ht ν hν x y hxy k 1
  have hx := op_contract (echo_complete F (pulseAt_complete k a ρ j h ν)) 1 (input i x y)
  rw [input_unit i hxy] at hx
  rw [echo_weight,← predict_click i]
  exact lt_of_le_of_lt (squared_error hx (predict_bound i ν _ _ hxy 1))
    ((mul_lt_mul_of_pos_left hh (by norm_num : (0:ℝ) < 2)).trans_eq (by ring))

#print axioms signal
#print axioms response_gap
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
