import ClockFlow.MixClock

/-! The recovered reading has a sharp Born test. It moves
predictably even on inputs coherent across reading classes. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

open scoped Classical in
def event (C : Kit I) (x : Reading C) : Local I :=
  diagonal fun i => if label C i=x then 1 else 0

theorem sharp (C : Kit I) (x : Reading C) :
    (event C x).IsHermitian ∧ event C x * event C x = event C x := by
  classical
  constructor
  · ext i j : 1
    by_cases n : i=j <;> simp [event,n,Ne.symm]
  ext i j : 1
  by_cases n : i=j <;> simp [event,n]

theorem move_event (h : Made C U) (x : Reading C) :
    event C (permute h x) * U = U * event C x := by
  classical
  ext i j : 1
  rw [event,event,diagonal_mul,mul_diagonal]
  by_cases p : U i j=0
  · rw [p,zero_mul,mul_zero]
  have e : permute h (label C j) = label C i := predict h p
  rw [← e]
  simp [mul_comm]

theorem probability (h : Made C U) (x : Reading C) (M : Local I) :
    trace (event C (permute h x) * (U*M*Uᴴ)) = trace (event C x*M) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,move_event h,trace_mul_cycle,
    ← Matrix.mul_assoc,h.unit.1,Matrix.one_mul]

theorem move_product (u : Made C U) (v : Made C V) (x : Reading C) :
    motion (u.mul v) x = motion u (motion v x) := by
  obtain ⟨j,rfl⟩ := every C x
  obtain ⟨i,h⟩ := live (u.mul v).unit j
  obtain ⟨l,a,b⟩ := via h
  rw [predict _ h,predict v b,predict u a]

theorem still (u : Made C U) : inside C U ↔ ∀ x, motion u x=x := by
  constructor
  · intro h x
    obtain ⟨j,rfl⟩ := every C x
    obtain ⟨i,w⟩ := live u.unit j
    rw [predict u w]
    exact same.mpr (h w)
  intro h i j p
  exact same.mp ((predict u p).symm.trans (h _))

theorem nontrivial {x y : Reading C} (n : x ≠ y) (u : Made C U)
    (p : motion u x=y) : U≠1 := by
  intro e
  subst U
  exact n ((((still u).mp (fun _ _ => id_link)) x).symm.trans p)

end ClockFlow.Mixing
