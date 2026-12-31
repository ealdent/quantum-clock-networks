import SliceNeutralPoint
import TorusDefectPull

/-! Spatial translations on the entire occupation Hilbert space. -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (character turn)
open AntiWick.Infinite (AllMode AllOcc neutral component momentum Space End operator operator_inner operator_norm operator_selfAdjoint analyze analyze_sum mode law law_integral_turn)
open TorusUnitary (Path)
open Osgood (Detector TimeContinuous clockK clock_regular atPlanck)
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000
variable {s c a : ℝ} {u : Atlas s c}

open TorusAtlas.Clip.Defect (rotationOn rotation_norm phase modulus)

def rotor (j : I) (θ : ℝ) : Space →ₗᵢ[ℂ] Space where
  toFun := rotationOn (AntiWick.Infinite.component j) θ
  map_add' x y := by
    apply lp.ext
    funext μ
    exact mul_add (phase (AntiWick.Infinite.component j) θ μ) (x μ) (y μ)
  map_smul' r x := by
    apply lp.ext
    funext μ
    exact mul_left_comm (phase (AntiWick.Infinite.component j) θ μ) r (x μ)
  norm_map' := rotation_norm (AntiWick.Infinite.component j) θ

theorem rotor_entry (j : I) (θ : ℝ) (v : Space) (μ : AllOcc) :
    rotor j θ v μ = phase (AntiWick.Infinite.component j) θ μ * v μ := rfl

theorem rotor_cancel (j : I) (θ : ℝ) (v : Space) : rotor j θ (rotor j (-θ) v) = v := by
  apply lp.ext
  funext μ
  rw [rotor_entry,rotor_entry,← mul_assoc,phase,phase,← map_mul,character,character,
    ← Complex.exp_add]
  simp

/-- The pullback convention for wave amplitudes has character exp(-i d·p). -/
def T (d : X) : Space →ₗᵢ[ℂ] Space :=
  (rotor 2 (d 2)).comp ((rotor 1 (d 1)).comp (rotor 0 (d 0)))

theorem T_apply (d : X) (v : Space) :
    T d v = rotor 2 (d 2) (rotor 1 (d 1) (rotor 0 (d 0) v)) := rfl

theorem T_entry (d : X) (v : Space) (μ : AllOcc) :
    T d v μ = conj (Complex.exp (↑(∑ j : I, d j * momentum μ j) * Complex.I)) * v μ := by
  rw [T_apply,rotor_entry,rotor_entry,rotor_entry]
  simp only [phase,character,Fin.sum_univ_three,momentum,Complex.ofReal_add,add_mul,
    Complex.exp_add,map_mul]
  ring

theorem T_zero (v : Space) : T 0 v = v := by
  apply lp.ext
  funext μ
  simp [T_entry]

theorem T_add (d e : X) (v : Space) : T (d+e) v = T d (T e v) := by
  apply lp.ext
  funext μ
  rw [T_entry,T_entry,T_entry]
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,Complex.ofReal_add,Complex.exp_add,
    map_mul,mul_assoc]

theorem T_cancel (d : X) (v : Space) : T d (T (-d) v) = v := by
  rw [← T_add,add_neg_cancel,T_zero]

theorem T_fixed (d : X) (v : ↥neutral) : T d v.val = v.val := by
  apply lp.ext
  funext μ
  rw [T_entry]
  by_cases hm : momentum μ = 0
  · simp [hm]
  · rw [v.property μ hm,mul_zero]

theorem T_fixed_iff (v : Space) : (∀ d, T d v = v) ↔ v ∈ neutral := by
  refine ⟨fun h μ hm => ?_,fun hv d => T_fixed d ⟨v,hv⟩⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hm
  change momentum μ j ≠ 0 at hj
  have hs : ∑ i : I, ((π / momentum μ j) • axis j : X) i * momentum μ i = π := by
    simp [axis,ite_mul,div_mul_cancel₀ _ hj]
  have he := congrArg (fun z : Space => z μ) (h ((π / momentum μ j) • axis j))
  change T _ v μ = v μ at he
  rw [T_entry,hs,Complex.exp_pi_mul_I,map_neg,map_one,neg_one_mul] at he
  linear_combination - he / 2

theorem T_range (v : Space) (hv : ∀ d, T d v = v) :
    ∃ x : ↥neutral, neutral.subtypeₗᵢ x = v :=
  ⟨⟨v,(T_fixed_iff v).mp hv⟩,rfl⟩

#print axioms T_entry
#print axioms T_add
#print axioms T_fixed_iff
#print axioms T_range

end ADM.Slice.NeutralPoint
