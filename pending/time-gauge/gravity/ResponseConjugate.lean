import ResponsePull

/-! # Dilation conjugacy on every polynomial wave -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

abbrev Op := Module.End ℂ Wave

theorem path_add (s t : ℝ) (z : Q) : path (path z s) t = path z (s+t) := by
  apply Subtype.ext
  rw [← data_eq, ← data_eq (path z (s+t)),path_q,path_phi,path_q,path_phi,path_q,path_phi,
    smul_smul,smul_smul,← Real.exp_add,← Real.exp_add,show 4/3*t+4/3*s = 4/3*(s+t) by ring,
    show -t + -s = -(s+t) by ring]

theorem path_zero (z : Q) : path z 0 = z := by
  apply Subtype.ext
  rw [← data_eq,← data_eq z,path_q,path_phi,mul_zero,neg_zero,Real.exp_zero,one_smul,one_smul]

theorem precomp_mem (t : ℝ) (p : Wave) :
    (fun z => p.val (path z t)) ∈ Domain.space region.calculus.value := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  have h : (fun z => (Domain.wave region.calculus.value a b).val (path z t)) =
      (Domain.wave region.calculus.value (labels t a) (labels t b)).val := by
    funext z
    simp only [Domain.wave,Domain.amp,labels_ev]
  rw [h]
  exact Subtype.property _

def pre (t : ℝ) : Op where
  toFun p := ⟨fun z => p.val (path z t), precomp_mem t p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pre_at (t : ℝ) (p : Wave) (z : Q) : (pre t p).val z = p.val (path z t) := rfl

theorem pre_wave (t : ℝ) (p q : Poly L) :
    pre t (Domain.wave region.calculus.value p q) =
      Domain.wave region.calculus.value (labels t p) (labels t q) := by
  apply Subtype.ext
  funext z
  rw [pre_at]
  simp only [Domain.wave,Domain.amp,labels_ev]

theorem pre_inverse (t : ℝ) : pre t * pre (-t) = 1 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  change (pre t (pre (-t) p)).val z = p.val z
  rw [pre_at,pre_at,path_add,add_neg_cancel,path_zero]

def conj (t : ℝ) (A : Op) : Op := pre t * A * pre (-t)

theorem conj_act (t : ℝ) (A : Op) (p : Wave) (z : Q) :
    (conj t A p).val z = (A (pre (-t) p)).val (path z t) := rfl

theorem conj_br (t : ℝ) (A B : Op) :
    conj t (br A B) = br (conj t A) (conj t B) := by
  have h := pre_inverse (-t)
  rw [neg_neg] at h
  have e (p : Wave) : pre (-t) (pre t p) = p := LinearMap.congr_fun h p
  apply LinearMap.ext
  intro p
  change pre t (br A B (pre (-t) p)) =
    pre t (A (pre (-t) (pre t (B (pre (-t) p))))) -
    pre t (B (pre (-t) (pre t (A (pre (-t) p)))))
  rw [e,e,br_apply,map_sub]

theorem conj_add (t : ℝ) (A B : Op) : conj t (A+B) = conj t A + conj t B := by
  simp only [conj,mul_add,add_mul]

theorem conj_smul (t : ℝ) (a : ℂ) (A : Op) : conj t (a • A) = a • conj t A := by
  simp only [conj,mul_smul_comm,smul_mul_assoc]

theorem conj_mult (t : ℝ) (a : L) : conj t (mult a) = mult (pull t a) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  rw [conj_act,mult_apply,pre_at,path_add,add_neg_cancel,path_zero,mult_apply,pull_value]

#print axioms path_add
#print axioms path_zero
#print axioms precomp_mem
#print axioms pre_inverse
#print axioms conj_br
#print axioms conj_mult

end ADM.Quantum.Response
