import Formal.ClockIntervenePlusProjection

/-! A neutral two-valued flag at each site. The local writer is a unitary involution. It can leave the success and failure alternatives coherent. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
variable [Fintype I]

/-- A blank flag is false. Toggle it precisely on the uniform subspace. -/
def writer (x y : I × Bool) := test I (x.2 ^^ y.2) x.1 y.1

theorem writer_symmetry (x y : I × Bool) : conj (writer x y) = writer y x := by
  simp only [writer,hermitian,Bool.xor_comm y.2 x.2]

theorem start (x y : I) (b : Bool) :
    writer (x,false) (y,b) = probe I x y b := by simp [writer,probe]

theorem twice [Nonempty I] (x y : I × Bool) :
    ∑ z, writer x z * writer z y = diagOne x y := by
  simp_rw [← writer_symmetry y]
  rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool]
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  cases a <;> cases b <;> simp only [writer,product] <;>
    simp [test,diagOne,Prod.ext_iff]

theorem rows [Nonempty I] (x y : I × Bool) :
    ∑ z, writer x z * conj (writer y z) = diagOne x y := by
  simp only [writer_symmetry,twice]

abbrev Flags := Bool × Bool
def both : Flags := (true,true)

def mark (q : Question m) (z : Flags × Question m) :=
  probe (Fin m) q.1 z.2.1 z.1.1 * probe (Fin m) q.2 z.2.2 z.1.2

theorem two_local (q : Question m) (z : Flags × Question m) :
    mark q z = writer (q.1,false) (z.2.1,z.1.1) * writer (q.2,false) (z.2.2,z.1.2) := by
  rw [start,start]
  rfl

theorem marked [NeZero m] (x y : Question m) :
    ∑ z, mark x z * conj (mark y z) = diagOne x y := by
  let e : (Flags × Question m) ≃ (Fin m × Bool) × (Fin m × Bool) :=
    ⟨fun z => ((z.2.1,z.1.1),(z.2.2,z.1.2)),fun t => ((t.1.2,t.2.2),(t.1.1,t.2.1)),
      fun _ => rfl,fun _ => rfl⟩
  have a : diagOne x y = diagOne (x.1,false) (y.1,false) *
      diagOne (x.2,false) (y.2,false) := by
    by_cases h : x.1 = y.1 <;> simp [diagOne,Prod.ext_iff,h]
  rw [a,← rows,← rows]
  let f := fun t : (Fin m × Bool) × (Fin m × Bool) =>
    (writer (x.1,false) t.1 * conj (writer (y.1,false) t.1)) *
    (writer (x.2,false) t.2 * conj (writer (y.2,false) t.2))
  calc
    _ = ∑ z, f z := by
      refine Fintype.sum_equiv e _ _ fun z => ?_
      simp only [two_local,map_mul,f,e,Equiv.coe_fn_mk]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_mul]
      simp only [f,mul_sum]
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
