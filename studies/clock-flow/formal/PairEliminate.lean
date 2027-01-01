import ClockFlow.PairPivot

/-! Reduce a column within the nonblank space, preserving every
column already in its final form. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Cells Rungs
open scoped ComplexConjugate
variable {n : ℕ} {E : Links n}

theorem clear_column (c : Connected E) (U : Table n) (a : Word n)
    (p : a≠emptyWord n) (D : Finset (Word n)) (d : a ∉ D) (z : emptyWord n ∉ D) :
    ∃ W, Joint E W ∧ (∀ b ∈ D, (W*U) b a=0) ∧ (∀ t, t≠a → t ∉ D → Fixed W t) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,Joint.one,by simp,fun _ _ _ _ => Matrix.one_apply⟩
  | @insert b D _ ih =>
    obtain ⟨q,x⟩ : a≠b ∧ a∉D := by simpa using d
    obtain ⟨l,y⟩ : emptyWord n≠b ∧ emptyWord n∉D := by simpa using z
    obtain ⟨V,r,h,w⟩ := ih x y
    obtain ⟨G,g,e⟩ := eliminate ((V*U) a a) ((V*U) b a)
    refine ⟨_,(any_pair c p (Ne.symm l) q G g).mul r,?_,?_⟩
    · intro j t
      rw [Matrix.mul_assoc]
      change (plane a b G *ᵥ fun i => (V*U) i a) j = 0
      rw [plane_row]
      by_cases s : j=b
      · subst j; rw [if_neg (Ne.symm q),if_pos rfl]; exact e
      have nja : j≠a := by rintro rfl; contradiction
      rw [if_neg nja,if_neg s]
      exact h _ ((mem_insert.mp t).resolve_left s)
    intro i ne ni
    obtain ⟨u,v⟩ : i≠b ∧ i∉D := by simpa using ni
    exact fixed_mul (fixed_plane ne u G) (w _ ne v)

theorem other_nonempty (h : 2≤n) (a : Word n) : ∃ b : Word n, b≠emptyWord n ∧ a≠b := by
  let f : Word n := fun i => decide (i.val=0)
  let g : Word n := fun i => decide (i.val=1)
  have p : f≠emptyWord n := by
    intro e
    have w := congrFun e ⟨0,by omega⟩
    simp [f,emptyWord] at w
  have q : g≠emptyWord n := by
    intro e
    have w := congrFun e ⟨1,by omega⟩
    simp [g,emptyWord] at w
  have d : f≠g := by
    intro e
    have w := congrFun e ⟨0,by omega⟩
    simp [f,g] at w
  by_cases w : a=f
  · exact ⟨g,q,w.symm ▸ d⟩
  exact ⟨f,p,w⟩

theorem fix_column (c : Connected E) (many : 2≤n) (U : Table n) (r : Reversible U)
    (z : Fixed U (emptyWord n)) (a : Word n) :
    ∃ W, Joint E W ∧ Fixed (W*U) a ∧ (∀ t, Fixed U t → Fixed (W*U) t) := by
  classical
  by_cases f : Fixed U a
  · exact ⟨1,Joint.one,by rwa [one_mul],fun i h => by rwa [one_mul]⟩
  have p : a≠emptyWord n := by rintro rfl; contradiction
  let D := univ.filter (fun i => i≠a ∧ ¬ Fixed U i)
  obtain ⟨V,b,h,g⟩ := clear_column c U a p D (by simp [D]) (by simp [D,z])
  have keep (t : Word n) (e : Fixed U t) : Fixed (V*U) t := by
    have d : t≠a := by rintro rfl; contradiction
    exact fixed_mul (g t d (by simp [D,e])) e
  have zeros (i : Word n) (q : i≠a) : (V*U) i a = 0 := by
    by_cases u : Fixed U i
    · rw [fixed_row (rev_mul b.unit r) (keep i u),if_neg q]
    exact h i (by simp [D,u,q])
  obtain ⟨l,o,d⟩ := other_nonempty many a
  have u := concentrated (rev_mul b.unit r) a zeros
  let P := plane a l (adjust ((V*U) a a))
  have m : Joint E P := any_pair c p o d _ (adjust_rev u)
  refine ⟨P*V,m.mul b,?_,?_⟩
  · intro i
    rw [Matrix.mul_assoc]
    simp only [P,mul_apply,phase_entry a l d,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
    by_cases v : i=a
    · subst i; rw [if_pos rfl,if_pos rfl]; exact u
    rw [if_neg v,if_neg v,one_mul]
    exact zeros i v
  intro t e
  rw [Matrix.mul_assoc]
  apply fixed_mul _ (keep t e)
  intro i
  have y : t≠a := by rintro rfl; contradiction
  unfold P
  rw [phase_entry a l d]
  by_cases x : i=t
  · subst i; simp [y]
  simp [x]

end ClockFlow.TwoSite
