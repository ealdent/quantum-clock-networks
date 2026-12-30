import HalfFockBase
import Mathlib.Analysis.Complex.RealDeriv

/-! # Actual directional derivatives on the cylinder algebra -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000

private def Along (v : R → R) (p q : P) : Prop :=
  ∀ h : R, HasDerivAt (fun t : ℝ => p.val (h + t • v h)) (q.val h) 0

private theorem Along.unique {v : R → R} {p q r : P} (a : Along v p q) (b : Along v p r) :
    q = r := ext fun h => (a h).unique (b h)

private theorem Along.add {v : R → R} {p q a b : P} (h : Along v p a) (k : Along v q b) :
    Along v (p+q) (a+b) := fun x => (h x).add (k x)

private theorem Along.scale {v : R → R} {p a : P} (c : ℂ) (h : Along v p a) :
    Along v (c • p) (c • a) := fun x => (h x).const_mul c

private theorem Along.mul {v : R → R} {p q a b : P} (h : Along v p a) (k : Along v q b) :
    Along v (p*q) (a*q+p*b) := by
  intro x
  have e := (h x).mul (k x)
  rw [zero_smul,add_zero] at e
  exact e

private theorem Along.lit (v : R → R) (z : ℂ) : Along v (lit z) 0 :=
  fun _ => hasDerivAt_const _ z

private theorem Along.field {v : R → R} {f : R} {q : P}
    (hq : ∀ h, q.val h = B f (v h)) : Along v (field f) q := by
  intro h
  simp_rw [field_val,hq,B_add,B_smul]
  simpa only [Complex.ofReal_one,one_mul] using
    (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (B f (v h))).const_add (B f h))

private def Admissible (v : R → R) := ∀ f : R, ∃ q : P, ∀ h, q.val h = B f (v h)

private theorem exists_along {v : R → R} (hv : Admissible v) (p : P) :
    ∃ q : P, Along v p q := by
  induction p using polys_induction with
  | constant z => exact ⟨_,.lit _ z⟩
  | add p q ih ik => exact ⟨_,ih.choose_spec.add ik.choose_spec⟩
  | step f p ih => exact ⟨_,(Along.field (hv f).choose_spec).mul ih.choose_spec⟩

private def action {v : R → R} (hv : Admissible v) : Module.End ℂ P where
  toFun p := (exists_along hv p).choose
  map_add' p q := (exists_along hv _).choose_spec.unique
    ((exists_along hv p).choose_spec.add (exists_along hv q).choose_spec)
  map_smul' c p := (exists_along hv _).choose_spec.unique
    (Along.scale c (exists_along hv p).choose_spec)

private theorem along_action {v : R → R} (hv : Admissible v) (p : P) :
    Along v p (action hv p) := (exists_along hv p).choose_spec

private theorem action_mul {v : R → R} (hv : Admissible v) (p q : P) :
    action hv (p*q) = action hv p * q + p * action hv q :=
  (along_action hv _).unique ((along_action hv p).mul (along_action hv q))

private theorem constant_ok (f : R) : Admissible (fun _ => f) :=
  fun g => ⟨lit (B g f),fun _ => rfl⟩

def d (f : R) : Module.End ℂ P := action (constant_ok f)

theorem d_mul (f : R) (p q : P) : d f (p*q) = d f p * q + p * d f q :=
  action_mul (constant_ok f) p q

theorem d_field (f g : R) : d f (field g) = lit (B g f) :=
  (along_action (constant_ok f) _).unique (.field fun _ => rfl)

theorem d_lit (f : R) (z : ℂ) : d f (lit z) = 0 :=
  (along_action (constant_ok f) _).unique (.lit _ z)

theorem d_one (f : R) : d f 1 = 0 := d_lit f 1

theorem d_step (f g : R) (p : P) :
    d f (field g * p) = B g f • p + field g * d f p := by
  rw [d_mul,d_field,lit_mul]

theorem deriv (f h : R) (p : P) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p.val (h+s • f)) ((d f p).val (h+t • f)) t := by
  have e := along_action (constant_ok f) p (h+t • f)
  have k := (hasDerivAt_id' t).sub_const t
  have r := e.scomp_of_eq t k (sub_self t).symm
  rw [one_smul] at r
  convert r using 1
  funext s
  simp only [Function.comp_apply,sub_smul]
  abel_nf

private theorem transport_ok (X : Vec R) : Admissible (transport X) := by
  intro f
  refine ⟨-field (transport X f),fun h => ?_⟩
  change -B (transport X f) h = _
  rw [skew,neg_neg]

def D (X : Vec R) : Module.End ℂ P := (-Complex.I) • action (transport_ok X)

theorem D_mul (X : Vec R) (p q : P) : D X (p*q) = D X p * q + p * D X q := by
  simp only [D,LinearMap.smul_apply,action_mul,smul_add,smul_mul_assoc,mul_smul_comm]

theorem D_field (X : Vec R) (f : R) :
    D X (field f) = Complex.I • field (transport X f) := by
  have e : action (transport_ok X) (field f) = -field (transport X f) := by
    apply (along_action _ _).unique
    apply Along.field
    intro h
    change -B (transport X f) h = _
    rw [skew,neg_neg]
  simp only [D,LinearMap.smul_apply,e,neg_smul,smul_neg,neg_neg]

theorem D_lit (X : Vec R) (z : ℂ) : D X (lit z) = 0 := by
  have e := (along_action (transport_ok X) _).unique (.lit _ z)
  rw [D,LinearMap.smul_apply,e,smul_zero]

theorem D_one (X : Vec R) : D X 1 = 0 := D_lit X 1

theorem D_eval (X : Vec R) (p : P) (h : R) :
    (D X p).val h = -Complex.I * (d (transport X h) p).val h :=
  congrArg ((-Complex.I) * ·) ((along_action (transport_ok X) p h).unique
    (along_action (constant_ok (transport X h)) p h))

#print axioms deriv
#print axioms D_eval
#print axioms D_field
#print axioms D_mul
end ADM.Quantum.HalfFock
