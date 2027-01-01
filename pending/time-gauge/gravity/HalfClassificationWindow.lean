import HalfClassification
import AlgebraicWindows

/-!
# Polynomial observations in disjoint smooth windows

A window specifies where its smearing functions are left unchanged.
If the product of two windows is zero then all cross covariances vanish.
Wick induction upgrades this to factorization for arbitrary polynomials
at every fixed variance.
-/
noncomputable section
namespace ADM.Quantum.Half.Classification
open TorusSpace Weight HalfFock HalfFock.Variance
open scoped InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1400000

variable {b c f g : R}

theorem orthogonal (hbc : b*c = 0) (hf : b*f = f) (hg : c*g = g) : B f g = 0 := by
  have hprod : f*g = 0 := by
    calc
      _ = (b*f)*(c*g) := by rw [hf,hg]
      _ = (b*c)*(f*g) := by ring
      _ = 0 := by rw [hbc,zero_mul]
  rw [B,hprod,map_zero,Complex.ofReal_zero]

private def normalize (f : R) := (Real.sqrt (avg (f^2)))⁻¹ • f

private theorem normalize_unit (hf : 0 < avg (f^2)) : B (normalize f) (normalize f) = 1 := by
  have h : avg (normalize f * normalize f) = 1 := by
    rw [normalize,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hf.le,← sq,inv_mul_cancel₀ hf.ne']
  rw [B,h,Complex.ofReal_one]

theorem disjoint_units : ∃ b c f g : R, b*c = 0 ∧ b*f = f ∧ c*g = g ∧
    B f f = 1 ∧ B g g = 1 := by
  obtain ⟨F,w,hw,hd,hp⟩ := Algebraic.windows 1
  refine ⟨w 0,w 1,normalize (F 0),normalize (F 1),hd 0 1 (by decide),?_,?_,
    normalize_unit (hp 0),normalize_unit (hp 1)⟩
  · rw [normalize,mul_smul_comm,hw]
  · rw [normalize,mul_smul_comm,hw]

inductive Window (b : R) : P → Prop
  | scalar (z : ℂ) : Window b (lit z)
  | add {p q : P} : Window b p → Window b q → Window b (p+q)
  | step {f : R} {p : P} : b*f = f → Window b p → Window b (HalfFock.field f * p)

variable {p q : P}

theorem Window.transverse (hbc : b*c = 0) (hf : b*f = f) (hq : Window c q) : d f q = 0 := by
  induction hq with
  | scalar z => exact d_lit f z
  | add _ _ hp hq => rw [map_add,hp,hq,add_zero]
  | step hg _ ih =>
    rw [d_step,B_symm,orthogonal hbc hf hg,zero_smul,ih,mul_zero,add_zero]

private def iter : List R → Module.End ℂ P
  | [] => LinearMap.id
  | f::fs => (iter fs).comp (d f)

private theorem iter_cons (f : R) (fs : List R) (p : P) :
    iter (f::fs) p = iter fs (d f p) := rfl

theorem Window.factor (a : ℝ) (hbc : b*c = 0) (hp : Window b p) (hq : Window c q) :
    moment a (p*q) = moment a p * moment a q := by
  suffices h : ∀ vs, moment a (iter vs p * q) = moment a (iter vs p) * moment a q from h []
  induction hp with
  | scalar z =>
    intro vs
    cases vs with
    | nil =>
      change moment a (lit z*q) = moment a (lit z) * moment a q
      rw [lit_mul,map_smul,moment_lit,smul_eq_mul]
    | cons f fs => rw [iter_cons,d_lit,map_zero,zero_mul,map_zero,zero_mul]
  | add _ _ ih ik =>
    intro vs
    rw [map_add,add_mul,map_add,ih,ik,map_add,add_mul]
  | @step f p hf hp ih =>
    clear hp
    intro vs
    induction vs generalizing p with
    | nil =>
      change moment a (HalfFock.field f * p * q) = moment a (HalfFock.field f * p) * moment a q
      rw [mul_assoc,moment_step,moment_step,d_mul,hq.transverse hbc hf,mul_zero,add_zero]
      have e : moment a (d f p*q) = moment a (d f p) * moment a q := ih [f]
      rw [e,mul_assoc]
    | cons g gs k =>
      rw [iter_cons,d_step,map_add,map_smul,add_mul,smul_mul_assoc,
        map_add,map_smul,ih, map_add,map_smul,add_mul,smul_mul_assoc]
      rw [k (fun vs => ih (g::vs))]

#print axioms disjoint_units
#print axioms Window.transverse
#print axioms Window.factor
end ADM.Quantum.Half.Classification
