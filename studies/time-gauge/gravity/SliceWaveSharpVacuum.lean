import SliceWaveSharpWeak

/-! # The bounded lift and the full wave create exactly the same packet from vacuum. -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Bounded
open Particles (Occ H E j space time evolution rot project fixed ground vacuum)
open scoped InnerProduct
open ContinuousLinearMap

variable {δ : ℝ}

theorem empty_down : (up†) ground.val = 0 := by
  have h := congrArg (fun v => (up†) v) defect_ground
  dsimp only at h
  rw [defect_eq,map_sub,up_id,sub_self] at h
  exact h.symm

theorem create (k : Momentum) : j (Particles.raise k vacuum) = site k ground.val := by
  apply lp.ext
  funext μ
  rw [Particles.raise_apply,entry_site,show inc ground.val = j vacuum from rfl]
  by_cases hm : k ∈ μ
  · rw [if_pos hm,vacuum,Particles.ket_coeff]
    by_cases he : μ.erase k = 0
    · have eq := Multiset.cons_erase hm
      rw [he] at eq
      rw [if_pos he,← eq]
      simp [Particles.amp]
    rw [if_neg he,mul_zero]
  rw [if_neg hm,Multiset.count_eq_zero_of_notMem hm,Particles.amp_zero,zero_mul]

theorem ground_eq (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    action t δ x ground.val = Particles.output t δ x ground := by
  rw [action_eq,defect_ground,meter,add_apply,smul_apply,smul_apply,empty_down,
    smul_zero,add_zero,map_smul,tail_eq hd hu,
    show inc (up ground.val) = site 0 ground.val from rfl]
  rw [Particles.output,Particles.wave_eq hd hu]
  let a := amplitude δ t x
  have ha := amplitude_sum hd hu t x
  change _ = ∑' k, Particles.term a k vacuum
  symm
  have he := (hasSum_ite_eq (0:Momentum) (zeroAmp t • site 0 ground.val)).add
    (scatter_sum ha ground.val)
  refine (he.congr_fun fun k => ?_).tsum_eq
  rw [Particles.term,Particles.vacuum_zero,map_zero,smul_zero,add_zero,create,ray]
  by_cases hk : k = 0
  · subst k
    simp [a,amplitude_zero hd hu]
  simp only [if_neg hk,zero_add,a]

theorem vacuum_cost (hd : 0 < δ) (hs : δ ≤ 1/(6*π)) (r : ℝ) (x : X) :
    Particles.floorCost / δ ≤ ‖action r δ x ground.val‖ ∧
      ‖action r δ x ground.val‖ ≤ bound / δ := by
  rw [ground_eq hd (Particles.small hs)]
  exact Particles.sharp_vacuum hd hs r x

theorem op_cost (hd : 0 < δ) (hs : δ ≤ 1/(6*π)) (r : ℝ) (x : X) :
    Particles.floorCost / δ ≤ ‖lift r δ x‖ ∧ ‖lift r δ x‖ ≤ ceiling / δ := by
  refine ⟨(vacuum_cost hd hs r x).1.trans ?_,lift_bound hd (Particles.small hs) _ _⟩
  simpa only [inc.norm_map,Particles.ground_unit,mul_one] using
    (lift r δ x).le_opNorm (inc ground.val)

#print axioms ground_eq
#print axioms vacuum_cost
#print axioms op_cost
end Bounded
end ADM.Slice.WaveSharp
