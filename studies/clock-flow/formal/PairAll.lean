import ClockFlow.PairEliminate

/-! Every unitary on the legal space is generated exactly by
energy-preserving operations along connected pairs. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Rungs Cells
variable {n : ℕ} {E : Links n}

theorem reduce_set (c : Connected E) (many : 2≤n) (U : Table n) (r : Reversible U)
    (z : Fixed U (emptyWord n)) (D : Finset (Word n)) :
    ∃ W, Joint E W ∧ Fixed (W*U) (emptyWord n) ∧ ∀ i ∈ D, Fixed (W*U) i := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨1,Joint.one,by rwa [one_mul],by simp⟩
  | @insert a D _ ih =>
    obtain ⟨V,h,b,w⟩ := ih
    obtain ⟨Y,g,k,j⟩ := fix_column c many _ (rev_mul h.unit r) b a
    refine ⟨Y*V,g.mul h,?_,?_⟩
    · rw [Matrix.mul_assoc]; exact j _ b
    intro i u
    rw [Matrix.mul_assoc]
    rcases mem_insert.mp u with e|e
    · subst i; exact k
    exact j _ (w i e)

theorem universal (c : Connected E) (many : 2≤n) (U : Table n) :
    Joint E U ↔ Reversible U ∧ Fixed U (emptyWord n) := by
  constructor
  · exact fun u => ⟨u.unit,u.column⟩
  rintro ⟨r,z⟩
  obtain ⟨W,g,_,w⟩ := reduce_set c many U r z univ
  have e : W*U=1 := Matrix.ext fun i j => by rw [w j (mem_univ _) i,one_apply]
  have v : U=Wᴴ := by
    calc
      _ = Wᴴ * (W*U) := by rw [← Matrix.mul_assoc,g.unit.1,one_mul]
      _ = Wᴴ := by rw [e,mul_one]
  exact v.symm ▸ g.adjoint

def forbidden (n : ℕ) : Table n :=
  diagonal (fun s => if s=emptyWord n then 1 else 0)

theorem Joint.conserves {U : Table n} (h : Joint E U) :
    U*forbidden n=forbidden n ∧ forbidden n*U=forbidden n := by
  constructor <;> apply Matrix.ext <;> intro i j
  · rw [forbidden,mul_diagonal,diagonal_apply]
    by_cases v : j=emptyWord n
    · subst j; simp [h.column]
    by_cases u : i=j
    · subst i; simp [v]
    simp [v,u]
  rw [forbidden,diagonal_mul,diagonal_apply]
  by_cases u : i=emptyWord n
  · subst i; simp [h.blank j]
  simp [u]

end ClockFlow.TwoSite
