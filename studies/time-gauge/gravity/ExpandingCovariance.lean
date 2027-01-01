import ExpandingTilt

/-! # Polynomial dressing preserves any invariant bracket -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

private def δ (a : L) (A : Op) : Op := br A (mult a)

variable (a : L) (A B : Op)
private theorem diff_add : δ a (A+B) = δ a A + δ a B := left_add _ _ _
private theorem diff_zero : δ a 0 = 0 := left_zero _
private theorem diff_br : δ a (br A B) = br (δ a A) B + br A (δ a B) := jacobi _ _ _

theorem tilt_br (c : ℂ) (p : Twice A) (q : Twice B) (h : br (br A B) (mult a) = 0) :
    br (tilt c a A) (tilt c a B) = br A B := by
  have p3 : δ a (δ a (δ a A)) = 0 := p a a a
  have q3 : δ a (δ a (δ a B)) = 0 := q a a a
  have h1 : δ a (br A B) = 0 := h
  rw [diff_br] at h1
  have h2 := congrArg (δ a) h1
  simp only [diff_add,diff_br,diff_zero] at h2
  have h3 := congrArg (δ a) h2
  simp only [diff_add,diff_br,diff_zero,p3,q3,left_zero,right_zero,add_zero,zero_add] at h3
  have h4 := congrArg (δ a) h3
  simp only [diff_add,diff_br,diff_zero,p3,q3,left_zero,right_zero,add_zero,zero_add] at h4
  let X := δ a A
  let Y := δ a B
  let X' := δ a X
  let Y' := δ a Y
  have k : br X' Y' = 0 := by
    calc
      _ = (1/6:ℂ) • ((br X' Y'+br X' Y') + (br X' Y'+br X' Y') +
        (br X' Y'+br X' Y')) := by module
      _ = 0 := by
        have e : (br X' Y'+br X' Y') + (br X' Y'+br X' Y') +
            (br X' Y'+br X' Y') = 0 := by
          unfold X' Y' X Y
          rw [← h4]
          abel
        rw [e,smul_zero]
  have j : br X' Y + br X Y' = 0 := by
    calc
      _ = (1/3:ℂ) • ((br X' Y+br X Y') + (br X' Y+br X Y') +
        (br X' Y+br X Y')) := by module
      _ = 0 := by
        have e : (br X' Y+br X Y') + (br X' Y+br X Y') +
            (br X' Y+br X Y') = 0 := by
          unfold X' Y' X Y
          rw [← h3]
          abel
        rw [e,smul_zero]
  change br (A + c • X + (c^2/2) • X') (B + c • Y + (c^2/2) • Y') = br A B
  calc
    _ = br A B + c • (br X B + br A Y) +
        (c^2/2) • ((br X' B + br X Y) + (br X Y + br A Y')) +
        (c^3/2) • (br X' Y + br X Y') + (c^4/4) • br X' Y' := by
      simp only [left_add,right_add,left_smul,right_smul]
      module
    _ = _ := by
      change br X B + br A Y = 0 at h1
      change (br X' B + br X Y) + (br X Y + br A Y') = 0 at h2
      rw [h1,h2,j,k,smul_zero,smul_zero,smul_zero,smul_zero]
      abel

#print axioms tilt_br

end ADM.Quantum.Response
