import OrderTensorAgreement
import TensorTailPartial

/-! # Interacting vacuum sums fail at finite scale in physical tensor directions -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

open Family
variable {B : Theory} {n k l : ℤ} {p q : Wave}

open Gradient

variable (P : Lifted B)

theorem truncated (t : ℝ) :
    Truncates B.c (Real.exp (-2/3*t)) (fun z => Lifted.factor B (path z t))
      (fun j z => P.answer (2*j) 1 0 [] (path z t)) := by
  intro j z hz
  have e : Retarded.fixed z 0 = z := by
    simpa only [rescalar,hz,smul_zero] using rescalar_zero z
  have h : path z t = rescale (4/3*t) z := by
    rw [path,hz,smul_zero,e]
  change P.answer (2*j) 1 0 [] (path z t) = _
  rw [Lifted.answer,Lifted.empty,one_mul,zero_mul,add_zero,Lifted.low,
    agree_zero P _ _ (by rw [path_phi,hz,smul_zero]),front,show (2*j+1)/2 = j by omega]
  congr 1
  rw [h]
  simp only [partialWave,Submodule.coe_sum,Finset.sum_apply,packet_scale,ex]

theorem no_tensor_limit (t : ℝ) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      linearShifts.mkQ (polarizedMode k a b) ≠ 0 ∧
      ∀ L : ℂ, ¬ Tendsto (fun i => secondAt
        (fun z => P.answer i 1 0 [] (path z t))
        (polarizedMode k a b) (polarizedMode k a b)) atTop (𝓝 L) := by
  have h := (truncated P t).no_limit (Lifted.branch_ne B) (Real.exp_pos _)
    (Multiplier.phase_path _ t) (Lifted.factor_ne B _)
  have ht : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ => show j ≤ 2*j by omega) tendsto_id
  filter_upwards [h] with k hk
  refine ⟨hk.1,fun a b e => ⟨(hk.2 a b e).1,fun L l => ?_⟩⟩
  exact (hk.2 a b e).2 L (l.comp ht)

#print axioms truncated
#print axioms no_tensor_limit

end TensorSeries
end Order

end ADM.Quantum.Response
