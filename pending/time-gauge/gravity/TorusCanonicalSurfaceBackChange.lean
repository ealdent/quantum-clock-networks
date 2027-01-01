import TorusCanonicalSurfaceBack

/-! # Recovering the signed phase from disturbance without sorting the first outcomes -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}


namespace Back
open Successive (fork fork_plus fork_minus Complete fork_complete outcome)
open Pair.Sample (ev)
variable {U V : End} {ω ζ : ℂ} {x : ↥neutral}

private theorem par (U : End) (x y : ↥neutral) :
    characteristic U ((1/2:ℂ) • (x+y)) + characteristic U ((1/2:ℂ) • (x-y)) =
      (characteristic U x + characteristic U y)/2 := by
  simp only [characteristic,map_smul,map_add,map_sub,inner_smul_left,inner_smul_right,
    map_div₀,map_one,map_ofNat,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  ring

private theorem char_smul (U : End) (hz : ‖ζ‖ = 1) (x : ↥neutral) :
    characteristic U (ζ • x) = characteristic U x := by
  rw [characteristic,inner_smul_left,map_smul,inner_smul_right,← mul_assoc,Complex.conj_mul',
    hz,Complex.ofReal_one,one_pow,one_mul]
  rfl

theorem discard_eq (U V : End) (x : ↥neutral) :
    discarded U V x = (characteristic U ((U*V) x) + characteristic U ((V*U) x))/2 := by
  rw [discarded,Fin.sum_univ_two,first,Causal.arm_zero,Causal.arm_one]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
  rw [par,char_smul U Complex.norm_I]

private theorem char_diff (hu : U ∈ unitary End) {x y : ↥neutral}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖characteristic U x - characteristic U y‖ ≤ 2*‖x-y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪x,U y⟫_ℂ _).trans ?_
  unfold characteristic
  rw [← inner_sub_right,← map_sub,← inner_sub_left,two_mul]
  apply add_le_add
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [hx,Causal.apply_norm hu,one_mul])
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [Causal.apply_norm hu,hy,mul_one])

private theorem char_U (hu : U ∈ unitary End) (x : ↥neutral) :
    characteristic U (U x) = characteristic U x :=
  (Causal.gate hu).inner_map_map x (U x)

/-- The reference pulse changes a measurable characteristic of the payload. -/
theorem moved (hq : Causal.Report U V ω x ε) (hx : ‖x‖ = 1) :
    ‖characteristic U (V x) - ω * characteristic U x‖ < ε := by
  have eq : characteristic U (V x) - ω * characteristic U x =
      ⟪V x, (U*V) x - ω • (V*U) x⟫_ℂ := by
    rw [inner_sub_right,inner_smul_right,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,show ⟪V x,V (U x)⟫_ℂ = ⟪x,U x⟫_ℂ from
        (Causal.gate hq.second).inner_map_map x (U x)]
    rfl
  rw [eq]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  rw [Causal.apply_norm hq.second,hx,one_mul]
  exact hq.gap

/-- Discarding both order outcomes leaves the same change to within the
exchange error, despite the exact two-pulse measurement. -/
theorem ignored (hq : Causal.Report U V ω x ε) (hx : ‖x‖ = 1) :
    ‖discarded U V x - ω * characteristic U x‖ < 2*ε := by
  have hu : ‖(U*V) x‖ = 1 := by
    rw [ContinuousLinearMap.mul_apply,Causal.apply_norm hq.first,Causal.apply_norm hq.second,hx]
  have hv : ‖ω • (V*U) x‖ = 1 := by
    rw [norm_smul,hq.unit,one_mul,ContinuousLinearMap.mul_apply,Causal.apply_norm hq.second,
      Causal.apply_norm hq.first,hx]
  have hin := (char_diff hq.first hu hv).trans_lt (mul_lt_mul_of_pos_left hq.gap (by norm_num))
  rw [char_smul U hq.unit,ContinuousLinearMap.mul_apply U,char_U hq.first] at hin
  refine (norm_sub_le_norm_sub_add_norm_sub _ (characteristic U (V x)) _).trans_lt ?_
  rw [two_mul]
  refine add_lt_add ?_ (moved hq hx)
  rw [discard_eq,ContinuousLinearMap.mul_apply U,char_U hq.first,
    show ∀ a b : ℂ, (a+b)/2-a = -(a-b)/2 by intros;ring,
    norm_div,norm_neg,Complex.norm_ofNat]
  linarith

#print axioms discard_eq
#print axioms moved
#print axioms ignored
end Back
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
