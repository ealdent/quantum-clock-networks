import SlicePulseRate
import TorusOrbitFlowReplace
import TorusPacketFixed

/-! # A globally bounded C² cylinder that detects departure from any fixed launch neighborhood -/
noncomputable section
namespace ADM.Slice.Restart
open Quantum Filter Set
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (turn Invariant)
open AntiWick.Infinite (neutral AllMode End embed vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized vacuum_localized)
open LatticeCharge (Site)
open TorusQuantum (Mode)
open Motion (Launch WaveBounds label)
open Motion.Readout (meter speed speed_pos)
open Osgood (Detector Probe BddTwo expect expect_centered expect_le atPlanck atPlanck_pos
  atPlanck_width atPlanck_limit unitFrame classicalRate fullBracket classicalRate_bound
  fullBracket_joint physical_bracket shearDetector_lifts shearProbe_smooth shearX)
open Sharp.Free (path)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a T p ε η δ h r t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {j : Fin 5} {γ : ℝ → TorusAtlas.State} {α : Labels} {ψ : ℝ → ↥neutral}

open Osgood (saturate saturate_eq saturate_turn bounded_cylinder)
open AntiWick.Infinite.Packet (centered_cylinder)
open TorusAtlas.Clip (denominator factor denom_pos)

private theorem small_cap {κ : Type} [Fintype κ] {R : ℝ} (hR : 0 < R) {z : κ → ℂ}
    (hz : ‖saturate R z‖ < R/2) : saturate R z = z := by
  refine saturate_eq hR ((pi_norm_lt_iff (half_pos hR)).mpr ?_)
  intro i
  have hi := (pi_norm_lt_iff (half_pos hR)).mp hz i
  by_contra! he
  have h₂ : 1 ≤ 4*(‖z i‖^2/R^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hR)]
    nlinarith [pow_le_pow_left₀ (half_pos hR).le he 2]
  have hd : denominator (‖z i‖^2/R^2) ≤ 4*(‖z i‖^2/R^2) := by
    unfold denominator
    have h := mul_le_of_le_one_right (sub_nonneg.mpr h₂)
      (Real.smoothTransition.le_one (4*(‖z i‖^2/R^2)-1))
    linarith
  have hsq := pow_lt_pow_left₀ hi (norm_nonneg _) (show 2 ≠ 0 by decide)
  rw [saturate,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,factor,inv_pow,
    Real.sq_sqrt (denom_pos _).le,inv_mul_lt_iff₀ (denom_pos _)] at hsq
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hR)] at hd
  nlinarith

/-- A center fixed under all three translations, including the vacuum and shear launches. -/
def Fixed (α : Labels) : Prop :=
  ∀ j : I, ∀ r, turn (AntiWick.Infinite.component j) r α = α

theorem cylinder (ha : Fixed α) {U : Set Labels} (hU : U ∈ 𝓝 α) :
    ∃ (S : Finset Site) (H : Probe (Mode S)) (B : Detector) (b : ℝ), 0 < b ∧
      BddTwo H ∧ B.Lifts (embed S) H ∧ Continuous B.value ∧ B.value α = 0 ∧
      (∀ z, 0 ≤ B.value z) ∧ ∀ z, B.value z < b → z ∈ U := by
  obtain ⟨S,d,hd,hu⟩ := centered_cylinder hU
  let Z := α ∘ embed S
  let R := 2 * (‖Z‖ + d)
  have hr : 0 < R := by unfold R; positivity
  let f (y : Mode S → ℂ) := ∑ i, ‖Z i - y i‖^2
  have hf : ContDiff ℝ 2 f := by
    exact ContDiff.sum (fun i _ => (contDiff_const.sub (contDiff_apply ℝ ℂ i)).norm_sq ℝ)
  obtain ⟨H,hH,he⟩ := bounded_cylinder hf hr
  have hi : ∀ j : I, Invariant (AntiWick.Infinite.component j) (H.extend (embed S)).value := by
    intro j t z
    let v := AntiWick.Infinite.component j ∘ embed S
    have hZ : turn v t Z = Z := congrArg (fun y : Labels => y ∘ embed S) (ha j t)
    change H.value (turn v t (z ∘ embed S)) = H.value (z ∘ embed S)
    rw [he,saturate_turn,he]
    unfold f
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => lhs; arg 1; lhs; rw [← hZ]
    rw [turn,turn,← mul_sub,norm_mul,Bargmann.phase_norm,one_mul]
  let B : Detector := ⟨H.extend (embed S),hi⟩
  refine ⟨S,H,B,d^2,sq_pos_of_pos hd,hH,fun _ => rfl,?_,?_,?_,?_⟩
  · have hc : Continuous (fun y : Labels => y ∘ embed S) :=
      continuous_pi fun i => continuous_apply (embed S i)
    have hh : Continuous H.value := by
      rw [show H.value = f ∘ saturate R from funext he]
      exact hf.continuous.comp (Osgood.saturate_smooth R).continuous
    exact hh.comp hc
  · change H.value Z = 0
    rw [he,saturate_eq hr (show ‖Z‖ < R/2 from by unfold R; linarith)]
    simp [f]
  · intro z
    change 0 ≤ H.value _
    rw [he]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro z hz
    change H.value (z ∘ embed S) < d^2 at hz
    rw [he] at hz
    have he' : ‖Z - saturate R (z ∘ embed S)‖ < d := by
      refine (pi_norm_lt_iff hd).mpr fun i => ?_
      have hi' := (Finset.single_le_sum (f:=fun k => ‖Z k - saturate R (z ∘ embed S) k‖^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans_lt hz
      rw [Pi.sub_apply]
      exact lt_of_pow_lt_pow_left₀ 2 hd.le hi'
    have hs : ‖saturate R (z ∘ embed S)‖ < R/2 := by
      rw [norm_sub_rev] at he'
      unfold R
      linarith [norm_le_norm_sub_add (saturate R (z ∘ embed S)) Z]
    rw [small_cap hr hs] at he'
    exact hu z he'

#print axioms cylinder
end ADM.Slice.Restart
