import ClockFlow.RelativeExact

/-! Two levels suffice for a projector charge in any basis.
The register marks which of the two blocks a component belongs to. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

def pin (G : Obs J) (b : Bool) : Obs J := if b then G else 1-G

def mark (G : Obs J) : Matrix (Bool × J) J ℂ :=
  Matrix.of fun x j => pin G x.1 x.2 j

def flag : Obs Bool := diagonal fun b => if b then 1 else 0

def balanceCharge (G : Obs J) := here Bool G - there J flag

theorem marks (g : legal G) (b : Bool) : legal (pin G b) := by
  cases b
  · exact complement g
  exact g

theorem marked_iso (g : legal G) : (mark G)ᴴ * mark G = 1 := by
  have a (b : Bool) (i j : J) :
      ∑ k, (mark G)ᴴ i (b,k) * mark G (b,k) j = pin G b i j := by
    change ((pin G b)ᴴ * pin G b) i j = _
    rw [(marks g b).1.eq,(marks g b).2]
  ext i j : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,a,a]
  simp [pin]

omit [Fintype J] [DecidableEq J] in
theorem here_h (g : G.IsHermitian) : (here Bool G).IsHermitian := by
  ext ⟨b,i⟩ ⟨c,j⟩ : 1
  have x : star (G j i)=G i j := congrArg (fun M : Obs J => M i j) g.eq
  by_cases t : b=c <;> simp [here,t,Ne.symm,x]

omit [Fintype J] in
theorem flag_h : (there J flag).IsHermitian := by
  ext ⟨b,i⟩ ⟨c,j⟩ : 1
  cases b <;> cases c <;> by_cases u : i=j <;> simp [there,flag,u,Ne.symm]

omit [Fintype J] in
theorem charge_herm (g : G.IsHermitian) : (balanceCharge G).IsHermitian :=
  (here_h g).sub flag_h

theorem here_mark (G A : Obs J) (b : Bool) (i j : J) :
    (here Bool A * mark G) (b,i) j = (A * pin G b) i j := by
  cases b <;> simp [Matrix.mul_apply,Fintype.sum_prod_type,here,mark]

theorem charge_fixed (g : legal G) : balanceCharge G * mark G = 0 := by
  rw [balanceCharge,Matrix.sub_mul,sub_eq_zero]
  ext ⟨b,i⟩ j : 1
  rw [here_mark]
  have a : G * pin G false = 0 := by
    change G * (1-G)=0
    rw [Matrix.mul_sub,Matrix.mul_one,g.2,sub_self]
  have h : G * pin G true = G := g.2
  cases b
  · rw [a]
    simp [there,flag,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [h]
  simp [there,flag,Matrix.mul_apply,Fintype.sum_prod_type,mark,pin]

end ClockFlow.RelativeCode
