import WeightHalfSymbol

/-! # Cylindrical polynomials of a real smooth half-density
The algebra consists of actual complex-valued functions on all
smooth real fields. There is no positivity restriction on the field.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 190000

def B (f h : R) : ℂ := (avg (f*h) : ℂ)

theorem B_symm (f h : R) : B f h = B h f := by rw [B,B,mul_comm]
theorem B_zero (f : R) : B f 0 = 0 := by simp [B]
theorem B_add (f h k : R) : B f (h+k) = B f h + B f k := by simp [B,mul_add]
theorem B_smul (f h : R) (t : ℝ) : B f (t • h) = t * B f h := by
  simp [B]

inductive Generated : (R → ℂ) → Prop
  | const (z : ℂ) : Generated (fun _ => z)
  | add {p q} (hp : Generated p) (hq : Generated q) : Generated (p + q)
  | step (f : R) {p} (hp : Generated p) : Generated (B f * p)

theorem Generated.scale {p : R → ℂ} (hp : Generated p) (z : ℂ) :
    Generated ((fun _ => z) * p) := by
  induction hp with
  | const w => exact .const (z*w)
  | add _ _ ih ik => rw [mul_add]; exact .add ih ik
  | step f _ ih => rw [mul_left_comm]; exact .step f ih

theorem Generated.mul {p q : R → ℂ} (hp : Generated p) (hq : Generated q) :
    Generated (p*q) := by
  induction hp with
  | const w => exact hq.scale w
  | add _ _ ih ik => rw [add_mul]; exact .add ih ik
  | step f _ ih => rw [mul_assoc]; exact .step f ih

theorem Generated.adjoint {p : R → ℂ} (hp : Generated p) :
    Generated (fun h => conj (p h)) := by
  induction hp with
  | const z => exact .const (conj z)
  | add _ _ ih ik =>
    simp only [Pi.add_apply,map_add]
    exact .add ih ik
  | step f _ ih =>
    simp only [Pi.mul_apply,map_mul,B,Complex.conj_ofReal]
    exact .step f ih

def polys : Subalgebra ℂ (R → ℂ) where
  carrier := {p | Generated p}
  add_mem' := Generated.add
  mul_mem' := Generated.mul
  algebraMap_mem' := Generated.const

theorem constant_mem (z : ℂ) : (fun _ : R => z) ∈ polys := Generated.const z
theorem B_mem (f : R) : B f ∈ polys := by
  have h : Generated (B f * 1) := .step f (.const 1)
  rw [mul_one] at h
  exact h

abbrev P := ↥polys

def lit (z : ℂ) : P := ⟨_,constant_mem z⟩
def field (f : R) : P := ⟨_,B_mem f⟩

@[simp] theorem lit_val (z : ℂ) (h : R) : (lit z).val h = z := rfl
@[simp] theorem field_val (f h : R) : (field f).val h = B f h := rfl
theorem lit_mul (z : ℂ) (p : P) : lit z * p = z • p := rfl
theorem lit_one : lit 1 = 1 := rfl

@[ext] theorem ext {p q : P} (e : ∀ h, p.val h = q.val h) : p = q := Subtype.ext (funext e)

@[elab_as_elim] theorem polys_induction {motive : P → Prop}
    (constant : ∀ z, motive (lit z))
    (add : ∀ p q, motive p → motive q → motive (p+q))
    (step : ∀ f p, motive p → motive (field f * p)) (p : P) : motive p := by
  obtain ⟨p,h⟩ := p
  change Generated p at h
  induction h with
  | const z => exact constant z
  | add _ _ ih ik => exact add _ _ ih ik
  | step f _ ih => exact step f _ ih

def adj : P →ₛₗ[starRingEnd ℂ] P where
  toFun p := ⟨_,Generated.adjoint p.property⟩
  map_add' p q := ext fun h => map_add (starRingEnd ℂ) (p.val h) (q.val h)
  map_smul' c p := ext fun h => map_mul (starRingEnd ℂ) c (p.val h)

@[simp] theorem adj_val (p : P) (h : R) : (adj p).val h = conj (p.val h) := rfl
@[simp] theorem adj_field (f : R) : adj (field f) = field f :=
  ext fun h => Complex.conj_ofReal (avg (f*h))
@[simp] theorem adj_lit (z : ℂ) : adj (lit z) = lit (conj z) := rfl
@[simp] theorem adj_mul (p q : P) : adj (p*q) = adj p * adj q :=
  ext fun h => map_mul (starRingEnd ℂ) (p.val h) (q.val h)
@[simp] theorem adj_adj (p : P) : adj (adj p) = p :=
  ext fun h => starRingEnd_self_apply (p.val h)

theorem field_add (f g : R) : field (f+g) = field f + field g := by
  apply ext
  intro h
  change B _ h = B _ h + B _ h
  rw [B_symm,B_add,B_symm h f,B_symm h g]

theorem field_smul (c : ℝ) (f : R) : field (c • f) = (c : ℂ) • field f := by
  apply ext
  intro h
  change B _ h = (c : ℂ) * B _ h
  rw [B_symm,B_smul,B_symm h f]

def transport (X : Vec R) (f : R) : R :=
  chart.dir X f + (1/2:ℝ) • (chart.div X * f)

theorem skew (X : Vec R) (f g : R) : B (transport X f) g = -B f (transport X g) := by
  have e := total_derivative integral ((f*g) • X)
  rw [Electric.Chart.div_mul,Electric.Chart.dir_mul] at e
  change avg _ = 0 at e
  have h : transport X f * g + f * transport X g =
      f*g*chart.div X + (f*chart.dir X g + g*chart.dir X f) := by
    apply eval_ext
    intro x
    simp only [transport,map_mul,map_add,map_smul,smul_eq_mul]
    ring
  rw [B,B,eq_neg_iff_add_eq_zero,← Complex.ofReal_add,← map_add,h,e,Complex.ofReal_zero]

#print axioms polys_induction
#print axioms adj
#print axioms skew
end ADM.Quantum.HalfFock
