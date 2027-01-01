import HalfUnitaryLapse

/-! # Translations of real test fields on cylinder polynomials -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 215000

private theorem translate_mem (f : R) (p : P) : (fun x => p.val (x+f)) ∈ polys := by
  induction p using polys_induction with
  | constant z => exact constant_mem _
  | add p q ih ik => exact polys.add_mem ih ik
  | step g p ih =>
    change (fun x => B g (x+f) * p.val (x+f)) ∈ polys
    simp_rw [B_add]
    exact polys.mul_mem (polys.add_mem (B_mem _) (constant_mem _)) ih

def translate (f : R) : Module.End ℂ P where
  toFun p := ⟨_,translate_mem f p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_val (f : R) (p : P) (x : R) :
    (translate f p).val x = p.val (x+f) := rfl

theorem translate_add (f g : R) (p : P) :
    translate f (translate g p) = translate (f+g) p := by
  apply ext
  intro h
  rw [translate_val,translate_val,translate_val,add_assoc]

theorem translate_zero (p : P) : translate 0 p = p := by
  apply ext
  intro h
  rw [translate_val,add_zero]

theorem translate_lit (f : R) (c : ℂ) : translate f (lit c) = lit c := rfl

theorem translate_one (f : R) : translate f 1 = 1 := rfl

theorem translate_field (f g : R) :
    translate f (field g) = field g + lit (B g f) := ext fun x => B_add g x f

theorem translate_mul (f : R) (p q : P) :
    translate f (p*q) = translate f p * translate f q := rfl

theorem translate_adj (f : R) (p : P) :
    translate f (adj p) = adj (translate f p) := rfl

theorem translate_deriv (f g : R) (p : P) :
    translate f (d g p) = d g (translate f p) := by
  apply ext
  intro x
  have k := deriv g (x+f) p 0
  have h := deriv g x (translate f p) 0
  simp only [zero_smul,add_zero,translate_val] at h k
  rw [translate_val]
  exact k.unique (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    congrArg p.val (add_right_comm x f (t • g))))

theorem Tilt.translate_by {L : Moment} {a : R → ℂ} (h : Tilt L a) (f : R) :
    Tilt (L.comp (translate f)) (fun g => a g + B g f) := by
  intro g p
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    translate_mul,translate_field,add_mul,lit_mul,map_add,map_smul,smul_eq_mul,h,
    translate_deriv,add_mul,add_assoc]

theorem B_neg_left (g a : R) : B (-g) a = -B g a := by
  rw [B_symm,B_neg,B_symm]

def amplitude (f : R) := Complex.exp (-B f f/4)

theorem amplitude_real (f : R) : conj (amplitude f) = amplitude f := by
  rw [amplitude,B_self,← Complex.exp_conj]
  simp [map_ofNat]

theorem amplitude_neg (f : R) : amplitude (-f) = amplitude f := by
  rw [amplitude,amplitude,B_neg_left,B_neg,neg_neg]

theorem amplitude_zero : amplitude 0 = 1 := by
  simp [amplitude,B_zero]

#print axioms translate_deriv
#print axioms Tilt.translate_by
end ADM.Quantum.HalfFock
