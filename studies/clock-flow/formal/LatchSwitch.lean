import ClockFlow.Latch

/-! Action of one fixed conjugated group. The sectors label a pointer
predicate and its complement. No schedule occurs in the group law. -/
noncomputable section
namespace ClockFlow.Latch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : Type*} [AddGroup T]

def run (U : T → E ≃ₗᵢ[ℂ] E) (W : E ≃ₗᵢ[ℂ] E) (t : T) (v : E) :=
  W (U t (W.symm v))

theorem same_law (U : T → E ≃ₗᵢ[ℂ] E) (W : E ≃ₗᵢ[ℂ] E)
    (rule : ∀ s t v, U (s+t) v = U s (U t v)) (s t : T) (v : E) :
    run U W (s+t) v = run U W s (run U W t v) := by
  simp [run,rule]

omit [AddGroup T] in
theorem transfer (U : T → E ≃ₗᵢ[ℂ] E) (W G : E ≃ₗᵢ[ℂ] E)
    {x a b : E} {t : T} (blank : W x = x) (split : U t x = a+b)
    (left : W a = a) (right : W b = G b) :
    run U W t x = a + G b := by
  have i : W.symm x = x := by simpa only [blank] using W.symm_apply_apply x
  rw [run,i,split,map_add,left,right]

theorem error (a b : E) (G : E ≃ₗᵢ[ℂ] E)
    (orth : inner ℂ a (G b) = 0) (M : E →ₗ[ℂ] E)
    (p : M a = a) (q : M (G b) = 0) :
    ‖M (a+G b)‖^2 = ‖a‖^2 ∧ ‖a+G b‖^2 = ‖a‖^2+‖b‖^2 := by
  simp only [and_self,sq,map_add,p,q,add_zero,G.norm_map,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a (G b) orth]

/-- Three controlled flips copy the datum, then its receipt, then
consume the receipt to steer a separate output. -/
structure Bits where
  data : Bool
  first : Bool
  second : Bool
  lamp : Bool
  deriving DecidableEq

def writeA (x : Bits) := {x with first := xor x.first x.data}
def writeB (x : Bits) := {x with second := xor x.second x.first}
def readB (x : Bits) := {x with lamp := xor x.lamp x.second}
def stage (i : ℤ) (x : Bits) :=
  if i ≤ 0 then x else if i = 1 then writeA x
  else if i = 2 then writeB (writeA x) else readB (writeB (writeA x))

theorem reversible : Function.Involutive writeA ∧ Function.Involutive writeB ∧
    Function.Involutive readB := by
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨a,b,c,d⟩ <;> cases a <;> cases b <;> cases c <;>
    cases d <;> rfl

theorem use (x : Bool) (i : ℤ) :
    stage i ⟨x,false,false,false⟩ =
      ⟨x,decide (1 ≤ i) && x,decide (2 ≤ i) && x,decide (3 ≤ i) && x⟩ := by
  by_cases a : i ≤ 0
  · simp [stage,a,show ¬ 1 ≤ i by omega,show ¬ 2 ≤ i by omega,show ¬ 3 ≤ i by omega]
  by_cases b : i = 1
  · subst i; cases x <;> rfl
  by_cases c : i = 2
  · subst i; cases x <;> rfl
  simp [stage,a,b,c,show 1 ≤ i by omega,show 2 ≤ i by omega,show 3 ≤ i by omega,
    writeA,writeB,readB]

end ClockFlow.Latch
