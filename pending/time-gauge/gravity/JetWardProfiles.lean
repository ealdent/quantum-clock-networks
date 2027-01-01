import JetWardGrade
import Mathlib.LinearAlgebra.PiTensorProduct

/-! # Lapse families and the algebraic tensor product of their profiles -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 165000
set_option maxHeartbeats 950000

variable {ι : Type} [DecidableEq ι]
  {E : Type*} [AddCommGroup E] [Module ℝ E]

def slide (o i : ι) (t : R) (T : (ι → R) → E) (f : ι → R) :=
  T (Function.update f i (t*f i)) - T (Function.update f o (t*f o))

/-- All mixed words of n sine/cosine sliding differences vanish. -/
def Bound (o : ι) : ℕ → ((ι → R) → E) → Prop
  | 0, T => ∀ f, T f = 0
  | n+1, T => ∀ (i : ι) (t : R), Coord t → Bound o n (slide o i t T)

def response [Fintype ι] (w : ι → ℝ) (h : R) (T : (ι → R) → E) (f : ι → R) : E :=
  ∑ i, T (Function.update f i (h * d (f i) + w i • (d h * f i)))

abbrev Family (ι : Type) (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  MultilinearMap ℝ (fun _ : ι => R) E

abbrev Tensor (ι : Type) := PiTensorProduct ℝ (fun _ : ι => R)
def pure (f : ι → R) : Tensor ι := PiTensorProduct.tprod ℝ f

def rawSlot (i : ι) (a : Module.End ℝ R) : Module.End ℝ (Tensor ι) :=
  PiTensorProduct.map (R:=ℝ) (s:=fun _ : ι => R) (t:=fun _ : ι => R)
    (Function.update (fun _ : ι => (1 : Module.End ℝ R)) i a)

theorem rawSlot_pure (i : ι) (a : Module.End ℝ R) (f : ι → R) :
    rawSlot i a (pure f) = pure (Function.update f i (a (f i))) := by
  rw [rawSlot,pure,PiTensorProduct.map_tprod,pure]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp only [Function.update_self]
  · simp only [Function.update_of_ne e,Module.End.one_apply]

omit [DecidableEq ι] in
theorem tensor_ext {a b : Module.End ℝ (Tensor ι)} (h : ∀ f, a (pure f) = b (pure f)) :
    a = b := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  exact h

def slotLin (i : ι) : Module.End ℝ R →ₗ[ℝ] Module.End ℝ (Tensor ι) where
  toFun := rawSlot i
  map_add' a b := by
    apply tensor_ext
    intro f
    rw [LinearMap.add_apply,rawSlot_pure,rawSlot_pure,rawSlot_pure,LinearMap.add_apply]
    simp only [pure,MultilinearMap.map_update_add]
  map_smul' r a := by
    apply tensor_ext
    intro f
    change rawSlot i (r • a) (pure f) = (r • rawSlot i a) (pure f)
    rw [LinearMap.smul_apply,rawSlot_pure,rawSlot_pure,LinearMap.smul_apply]
    simp only [pure,MultilinearMap.map_update_smul]

def atSlot (i : ι) : Module.End ℝ R →ₐ[ℝ] Module.End ℝ (Tensor ι) :=
  AlgHom.ofLinearMap (slotLin i)
    (by
      apply tensor_ext
      intro f
      change rawSlot i 1 (pure f) = pure f
      rw [rawSlot_pure,Module.End.one_apply,Function.update_eq_self])
    (by
      intro a b
      apply tensor_ext
      intro f
      change rawSlot i (a*b) (pure f) = rawSlot i a (rawSlot i b (pure f))
      rw [rawSlot_pure,rawSlot_pure,rawSlot_pure,Function.update_self,Function.update_idem,
        Module.End.mul_apply])

theorem slot_pure (i : ι) (a : Module.End ℝ R) (f : ι → R) :
    atSlot i a (pure f) = pure (Function.update f i (a (f i))) :=
  rawSlot_pure i a f

theorem slot_other {i j : ι} (e : i ≠ j) (a b : Module.End ℝ R) (x : Tensor ι) :
    atSlot i a (atSlot j b x) = atSlot j b (atSlot i a x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    change atSlot i a (atSlot j b (r • pure f)) = atSlot j b (atSlot i a (r • pure f))
    simp only [map_smul,slot_pure,Function.update_of_ne e,Function.update_of_ne e.symm]
    rw [Function.update_comm e.symm]
  | add x y hx hy => simp only [map_add,hx,hy]

def coef (i : ι) : R →ₐ[ℝ] Module.End ℝ (Tensor ι) :=
  (atSlot i).comp (Algebra.lmul ℝ R)

theorem coef_pure (i : ι) (a : R) (f : ι → R) :
    coef i a (pure f) = pure (Function.update f i (a * f i)) := slot_pure i _ _

def slots (o : ι) : Slots ι (Tensor ι) where
  o := o
  m := coef
  p i := atSlot i d
  commute i j a b x := by
    by_cases he : i = j
    · subst j
      rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,mul_comm a b]
    · exact slot_other he (Algebra.lmul ℝ R a) (Algebra.lmul ℝ R b) x
  own i a x := by
    have e : d * Algebra.lmul ℝ R a = Algebra.lmul ℝ R a * d + Algebra.lmul ℝ R (d a) := by
      apply LinearMap.ext
      intro b
      exact (d_mul a b).trans (add_comm _ _)
    change atSlot i d (atSlot i (Algebra.lmul ℝ R a) x) =
      atSlot i (Algebra.lmul ℝ R a) (atSlot i d x) + atSlot i (Algebra.lmul ℝ R (d a)) x
    rw [← Module.End.mul_apply,← map_mul,e,map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply]
  other e a x := slot_other e d (Algebra.lmul ℝ R a) x

theorem slot_action [Fintype ι] (o : ι) (w : ι → ℝ) (h : R) (f : ι → R) :
    (slots o).action w h (pure f) = response w h pure f := by
  rw [Slots.action_apply,response]
  apply Finset.sum_congr rfl
  intro i _
  change coef i h (atSlot i d (pure f)) + w i • coef i (d h) (pure f) =
    pure (Function.update f i _)
  rw [slot_pure,coef_pure,Function.update_self,Function.update_idem,coef_pure]
  simp only [pure,MultilinearMap.map_update_add,MultilinearMap.map_update_smul]

theorem slide_pure (o i : ι) (t : R) (f : ι → R) :
    (slots o).gap i t (pure f) = slide o i t pure f := by
  change coef i t (pure f) - coef o t (pure f) = _
  rw [coef_pure,coef_pure]
  rfl

#print axioms atSlot
#print axioms slots
#print axioms slot_action
#print axioms slide_pure
end ADM.Quantum.JetWard
