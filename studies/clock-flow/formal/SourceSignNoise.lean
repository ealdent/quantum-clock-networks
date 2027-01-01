import ClockFlow.SourceSignProduct

/-! An exact linear error law for possibly different sign-flip rates in the two occupied sectors. -/
noncomputable section
namespace ClockFlow.SourceSign
open Matrix Finset Conserving
open Order (archive archive_density)
open Coherence (blend superpose actual copy system witness)
open Commands (total)
open Partition (Sharp)
open Interference (reading proposed Answers)
open Shifts
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U : Operator I} {K T : L → Operator I} {z : ℂ}

open Answer (dot)

def noisy (p q : ℝ) :=
  blend (1/2) (blend p (output true false) (output true true))
    (blend q (output false true) (output false false))

theorem normalized {p q : ℝ} (a : p ∈ Set.Icc (0:ℝ) 1) (b : q ∈ Set.Icc (0:ℝ) 1) :
    GroundRelation.density (noisy p q) :=
  Coherence.blend_ok (by norm_num) (by norm_num)
    (Coherence.blend_ok a.1 a.2 (valid _ _) (valid _ _))
    (Coherence.blend_ok b.1 b.2 (valid _ _) (valid _ _))

theorem sector (p q : ℝ) : system (H ())*noisy p q=0 := by
  simp only [noisy,blend,Matrix.mul_add,Matrix.mul_smul,zero,smul_zero,add_zero]

theorem level (p q : ℝ) : dot (noisy p q) test=1-(p+q)/2 := by
  simp [noisy,Coherence.blend_score,reads]
  ring

theorem correct : noisy 0 0=fixed := by
  rw [reconstruction]
  simp only [noisy,blend,output,zero_smul,sub_zero,one_smul,zero_add]

theorem exact {p q : ℝ} (a : 0≤p) (b : 0≤q) : noisy p q=fixed ↔ p=0 ∧ q=0 := by
  constructor
  · intro h
    have m := congrArg (fun X => dot X test) (h.trans correct.symm)
    dsimp only at m
    rw [level,level] at m
    constructor <;> linarith
  rintro ⟨rfl,rfl⟩
  exact correct

end ClockFlow.SourceSign
