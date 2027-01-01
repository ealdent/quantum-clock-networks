import DeSitterBurstNorm

/-! # Exact necessity and minimum norm for prescribed transition data -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Burst

variable (e : Catalog) (c t : ℝ) (B : Ordered e → ℂ)

def Reads (x : fixed e) := ∀ g : Ordered e,
  ⟪g.val.excited e c t,x⟫_ℂ = B g ∧ ⟪g.val.opposite e c t,x⟫_ℂ = -B g

theorem reads (h : Summable (fun g => ‖B g‖^2)) : Reads e c t B (synth e c t B) :=
  fun g => ⟨coefficient e c t B h g,opposite_coefficient e c t B h g⟩

theorem exists_iff :
    (∃ x : fixed e, Reads e c t B x) ↔ Summable (fun g => ‖B g‖^2) := by
  constructor
  · rintro ⟨x,hx⟩
    exact (necessary e c t B (x := x) fun g => (hx g).1).1
  · exact fun hs => ⟨_,reads e c t B hs⟩

theorem remainder_perp {x : fixed e} (hx : Reads e c t B x) :
    ⟪x-synth e c t B,synth e c t B⟫_ℂ = 0 := by
  have hs := (exists_iff e c t B).mp ⟨x,hx⟩
  rw [← (weak_sum e c t B hs (x-synth e c t B)).tsum_eq]
  refine (tsum_congr (g := fun _ : Ordered e => (0:ℂ)) ?_).trans (by simp)
  intro g
  rw [← inner_conj_symm _ (g.val.excited e c t),← inner_conj_symm _ (g.val.opposite e c t),
    inner_sub_right,inner_sub_right,(hx g).1,(hx g).2,coefficient e c t B hs,
    opposite_coefficient e c t B hs,sub_self,sub_self,map_zero,sub_zero,mul_zero]

theorem pythagoras {x : fixed e} (hx : Reads e c t B x) :
    ‖x‖^2 = ‖x-synth e c t B‖^2 + 2 * ∑' g, ‖B g‖^2 := by
  have h := norm_add_sq (𝕜 := ℂ) (x-synth e c t B) (synth e c t B)
  rw [sub_add_cancel,remainder_perp e c t B hx,norm_sq e c t B ((exists_iff e c t B).mp ⟨x,hx⟩)] at h
  simpa using h

theorem minimum {x : fixed e} (hx : Reads e c t B x) :
    ‖x‖^2 ≤ 2 * ∑' g, ‖B g‖^2 ↔ x = synth e c t B := by
  rw [pythagoras e c t B hx,add_le_iff_nonpos_left]
  constructor
  · intro h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))
  · rintro rfl
    simp

#print axioms exists_iff
#print axioms remainder_perp
#print axioms pythagoras
#print axioms minimum

end Burst

end ADM.Quantum.HJ.Flow.DeSitter.Torus
