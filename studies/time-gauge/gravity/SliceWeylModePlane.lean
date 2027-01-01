import SliceWeylModeResponse
import DeSitterFlowTransfer

/-! # Complete oscillator plane and its canonical normalization -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open HJ.Flow
open HJ.Flow.DeSitter (solution original)
variable {c k : ℝ}

theorem determinant (c : ℝ) (hk : 0 < k) (C D C' D' t : ℝ) :
    (solution c k hk C D).x t * (solution c k hk C' D').p t -
      (solution c k hk C D).p t * (solution c k hk C' D').x t =
      k/2 * (C*D' - D*C') := by
  have h := DeSitter.symplectic (DeSitter.original_det c k t) C D C' D'
  rw [(DeSitter.solution_original hk c C D t).1,(DeSitter.solution_original hk c C' D' t).2,
    (DeSitter.solution_original hk c C D t).2,(DeSitter.solution_original hk c C' D' t).1] at h
  rw [← h]
  field_simp

/-- The free, canonical pair (Q,P) is scaled by exactly √(2/k) on both
coordinates in the solution formula. -/
def unitSolution (c k : ℝ) (hk : 0 < k) (Q P : ℝ) :=
  solution c k hk (Real.sqrt (2 / k) * Q) (Real.sqrt (2 / k) * P)

theorem unit_determinant (c : ℝ) (hk : 0 < k) (Q P Q' P' t : ℝ) :
    (unitSolution c k hk Q P).x t * (unitSolution c k hk Q' P').p t -
      (unitSolution c k hk Q P).p t * (unitSolution c k hk Q' P').x t =
      Q*P' - P*Q' := by
  rw [unitSolution,unitSolution,determinant,
    show Real.sqrt (2 / k) * Q * (Real.sqrt (2 / k) * P') -
      Real.sqrt (2 / k) * P * (Real.sqrt (2 / k) * Q') =
      Real.sqrt (2 / k)^2 * (Q * P' - P * Q') by ring,Real.sq_sqrt (by positivity)]
  field_simp

/-- The formula spans every real solution of the Hamilton equations. -/
theorem solution_complete (hk : 0 < k) (f : DeSitter.Mode c k) :
    ∃ C D : ℝ, f = solution c k hk C D := by
  let M := original c k 0
  let C := M.adj.top (f.x 0) (2*f.p 0/k)
  let D := M.adj.bot (f.x 0) (2*f.p 0/k)
  have hm := DeSitter.right_inverse (DeSitter.original_det c k 0)
  have hx : M.top C D = f.x 0 := by
    dsimp only [C,D,M]
    rw [← DeSitter.comp_top,hm]
    simp [DeSitter.ident,Gowdy.UV.Step.top]
  have hp : M.bot C D = 2*f.p 0/k := by
    dsimp only [C,D,M]
    rw [← DeSitter.comp_bot,hm]
    simp [DeSitter.ident,Gowdy.UV.Step.bot]
  have he := DeSitter.solution_original hk c C D 0
  have hx' := hx.symm.trans he.1
  have hp' := (div_left_inj' hk.ne').mp (hp.symm.trans he.2)
  have hh := DeSitter.unique hk f (solution c k hk C D) 0 hx'
    (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hp')
  refine ⟨C,D,?_⟩
  generalize solution c k hk C D = g at hh ⊢
  cases f
  cases g
  obtain ⟨rfl,rfl⟩ := hh
  rfl

#print axioms determinant
#print axioms unit_determinant
#print axioms solution_complete
end ADM.Slice.Tidal.Mode
