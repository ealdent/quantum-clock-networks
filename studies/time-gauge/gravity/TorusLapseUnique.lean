import TorusLapseKernel
import LatticeShearPlanar

/-! # Stable and unique lapse and shift, without regularity assumptions on their Fourier tails -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
open LatticeGauge (parts strain_eq complete square normSq positive compare)
open Finset
variable {h Z : Tensor R}
variable {Y Y' : Tensor R} {n : ℝ} {f g : R} {X X' : Vec R}

theorem free_difference {A B : Tensor R} (ha : Free A) (hb : Free B) : Free (A-B) := by
  have h : (-1:ℝ) • B = -B := by
    funext i j
    apply eval_ext
    intro x
    simp
  rw [sub_eq_add_neg,← h]
  exact ha.add (hb.scale _)

theorem lie_shift_sub (X X' : Vec R) (h : Tensor R) :
    lie chart (X-X') h = lie chart X h - lie chart X' h := by
  funext i j
  simp only [lie,Pi.sub_apply,map_sub,sub_mul,mul_sub,sum_add_distrib,sum_sub_distrib]
  abel

theorem output_sub (h Y Y' Z : Tensor R) (f g : R) (X X' : Vec R) :
    output h (Y-Y') Z (f-g) (X-X') = output h Y Z f X - output h Y' Z g X' := by
  funext i j
  simp only [output_eq,lie_shift_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul]
  abel

theorem rate_sub (h Y Z : Tensor R) (f g : R) (X X' : Vec R) :
    metricRate h Z (f-g) (X-X') = output h Y Z f X - output h Y Z g X' := by
  rw [← output_sub,sub_self,output,add_zero]

theorem stability (hh : Free h) (hn : 0 ≤ n) (hs : 297*n ≤ 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n)
    (hu : Free (output h Y Z f X)) (hv : Free (output h Y' Z g X')) :
    (1 - 297*n)^2 * energy (f-g) (X-X') ≤ avg (pair (Y-Y') (Y-Y')) := by
  apply estimated hh hn hs ha hz
  rw [output_sub]
  exact free_difference hu hv

def Constant (X : Vec R) : Prop := ∀ j, X j = avg (X j) • (1:R)

theorem smooth_unique (hh : Free h) (hn : 0 ≤ n) (hs : 297*n < 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n) (hu : Free (output h Y Z f X)) :
    Free (output h Y Z g X') ↔ g = f ∧ Constant (X'-X) := by
  constructor
  · intro hv
    have hl : Free (metricRate h Z (g-f) (X'-X)) := by
      rw [rate_sub h Y]
      exact free_difference hv hu
    obtain ⟨he,hd⟩ := (kernel hh hn hs ha hz).mp hl
    exact ⟨sub_eq_zero.mp he,fun j => LatticeShear.gradient_constant fun i => hd i j⟩
  · rintro ⟨he,hc⟩
    have hl : Free (metricRate h Z (g-f) (X'-X)) := by
      refine (kernel hh hn hs ha hz).mpr ⟨sub_eq_zero.mpr he,fun i j => ?_⟩
      rw [hc j,Derivation.map_smul]
      simp
    rw [rate_sub h Y] at hl
    simpa only [sub_add_cancel] using hl.add hu

theorem with_mean (hc : Constant (X'-X)) (hm : ∀ j, avg (X' j) = avg (X j)) : X' = X := by
  funext j
  have e := hc j
  rw [Pi.sub_apply,map_sub,hm,sub_self,zero_smul] at e
  exact sub_eq_zero.mp e

theorem unique (hh : Free h) (hn : 0 ≤ n) (hs : 297*n < 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n)
    (hu : Free (output h Y Z f X)) (hv : Free (output h Y Z g X'))
    (hm : ∀ j, avg (X' j) = avg (X j)) : g = f ∧ X' = X := by
  obtain ⟨he,hc⟩ := (smooth_unique hh hn hs ha hz hu).mp hv
  exact ⟨he,with_mean hc hm⟩

#print axioms stability
#print axioms smooth_unique
#print axioms unique
end ADM.Quantum.TorusLapse
