import ClockFlow.RelativeBit

/-! The same logical charge acts on either factor. Anything
commuting with even one factor charge cannot see the relative side. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

theorem represented (g : legal G) :
    here Bool G * mark G = mark G * G ∧
    there J flag * mark G = mark G * G := by
  have e : here Bool G * mark G = mark G * G := by
    ext ⟨b,i⟩ j : 1
    have a : G * pin G b = pin G b * G := by
      cases b
      · change G*(1-G)=(1-G)*G
        rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one]
      rfl
    rw [here_mark,a]
    rfl
  have z := charge_fixed g
  rw [balanceCharge,Matrix.sub_mul,sub_eq_zero] at z
  exact ⟨e,z.symm.trans e⟩

variable {E : Obs (Bool × J)}

theorem one_lock (g : legal G)
    (p : here Bool G * E = E * here Bool G ∨ there J flag * E = E * there J flag) :
    G * pull (mark G) E = pull (mark G) E * G := by
  rcases p with a|a
  · exact pullback g.1 (here_h g.1) (represented g).1 a
  exact pullback g.1 flag_h (represented g).2 a

theorem private_side (h : Images X Y) (M : Obs I)
    (p : here Bool (plane X Y) * E = E * here Bool (plane X Y) ∨
      there J flag * E = E * there J flag) :
    let T := mark (plane X Y)
    trace (E * onlySide T (onlySide X M)) = trace (E * onlySide T (onlySide Y M)) := by
  dsimp only
  rw [prob (mark _),prob (mark _),from_input,from_input,indistinguishable h (one_lock (plane_legal h) p)]

theorem separate (A : Obs J) (R : Obs Bool) :
    here Bool A * there J R = there J R * here Bool A := by
  ext ⟨b,i⟩ ⟨c,j⟩ : 1
  cases b <;> cases c <;>
    simp [here,there,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,mul_comm]

end ClockFlow.RelativeCode
