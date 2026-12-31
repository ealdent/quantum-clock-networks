import SliceWaveSharpFast
import SliceWaveSharpDistinction

/-! # Positive-energy sharpness in dimension three for the exact local form test -/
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

variable {r t δ : ℝ}

theorem exact_match (v : E) (hd : 0 < |t-r|) (hu : |t-r| ≤ 1) :
    LocalForm.Match inc space (fun x => action r |t-r| x v) (action t |t-r| 0 v)
      (meter r v) (meter t v) (3/2) |t-r| 0 0 :=
  LocalForm.Match.of_exact (action_move r _ v)
    (fun x hx => action_form hd hu (r:=r) (t:=t) (x:=x) (y:=0) (by linarith) _ _)
    (action_project _ _ _ _) (action_project _ _ _ _)

theorem near (r : ℝ) : ∀ᶠ t : ℝ in 𝓝[≠] r, 0 < |t-r| ∧ |t-r| ≤ 1 := by
  have hc : ContinuousAt (fun t : ℝ => |t-r|) r := by fun_prop
  have hb := hc.eventually (gt_mem_nhds (show |r-r| < 1 by simp))
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hne
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr (show t ≠ r from hne)),(show |t-r| < 1 from ht).le⟩

theorem localOn (S : Set ℝ) (v : E) :
    LocalForm.LocalOn inc space meter action (3/2) 0 0 S v :=
  fun r _ => (near r).mono fun _ ht _ => exact_match v ht.1 ht.2

theorem budget_all (v : E) (t : ℝ) : LocalForm.Budget action (ceiling*‖v‖) v t := by
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with δ hd hu
  have h := (lift t δ 0).le_of_opNorm_le (lift_bound (show 0 < δ from hd)
    (show δ < 1 from hu).le t 0) (inc v)
  rw [inc.norm_map,div_mul_eq_mul_div,le_div_iff₀ hd] at h
  exact (mul_comm _ _).trans_le h

theorem ground_sensitive {c : ℝ} (hc : c < 2/π) (r : ℝ) :
    LocalForm.sensitive meter c ground.val r := by
  refine (near r).mono fun t ht => ?_
  rw [ground_response,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_lt_mul_of_pos_right hc ht.1).trans_le
    (Real.mul_abs_le_abs_sin (ht.2.trans (by linarith [Real.two_le_pi])))

#print axioms localOn
#print axioms budget_all
#print axioms ground_sensitive
#print axioms fast
#print axioms vacuum_cost
#print axioms compress_local
#print axioms Particles.sharp_on_core
#print axioms Particles.wave_local
#print axioms Particles.lower_energy
end Bounded
end ADM.Slice.WaveSharp
