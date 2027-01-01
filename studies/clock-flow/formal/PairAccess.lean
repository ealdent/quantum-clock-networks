import ClockFlow.PairPlane

/-! The punctured binary cube is connected. The reachable two-level
unitaries include those between every pair of legal words. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Cells Rungs
variable {n : ℕ} {E : Links n}

def matchRest (k : Fin n) (s t : Word n) := decide (∀ i, i≠k → t i=s i)

theorem exact_match (c : Connected E) (k : Fin n) (s : Word n)
    (h : ∃ i, i≠k ∧ s i=true) : AnyGate E k (matchRest k s) := by
  let S := univ.filter (fun i => i≠k ∧ s i=true)
  let T := univ.filter (fun i => i≠k ∧ s i=false)
  have e : matchRest k s = pattern S T := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [matchRest,pattern,ones,Bool.and_eq_true,decide_eq_true_eq,S,T,mem_filter,
      mem_univ,true_and]
    constructor
    · intro q
      exact ⟨fun i u => (q i u.1).trans u.2,fun i u => (q i u.1).trans u.2⟩
    rintro ⟨a,b⟩ i w
    cases v : s i
    · exact b i ⟨w,v⟩
    exact a i ⟨w,v⟩
  rw [e]
  obtain ⟨i,u,v⟩ := h
  exact select c k S T ⟨i,by simp [S,u,v]⟩ (by simp [S]) (by simp [T])

theorem targeted (s : Word n) (k : Fin n) (q : s k=false) (U : Qubit) :
    gate k (matchRest k s) U = plane s (set s k true) U := by
  apply operator_ext
  intro v r
  rw [gate_row,plane_row]
  by_cases h : matchRest k s r=true
  · rw [if_pos h]
    have a : r = set s k (r k) := by
      funext j
      by_cases w : j=k
      · subst j; rw [see]
      exact ((of_decide_eq_true h) j w).trans (away _ _ w).symm
    have m : s ≠ set s k true := by
      intro t
      have x := congrFun t k
      rw [q,see] at x
      contradiction
    cases b : r k
    · rw [b,← q,unchanged] at a
      subst r
      simp [add_comm,show set s k false=s by rw [← q,unchanged]]
    rw [b] at a
    subst r
    simp [Ne.symm m,add_comm,show set s k false=s by rw [← q,unchanged]]
  have u : r≠s := by intro g; subst r; simp [matchRest] at h
  have w : r≠set s k true := by
    intro g; subst r
    apply h; apply decide_eq_true
    intro i a
    exact away s true a
  rw [if_neg h,if_neg u,if_neg w]

theorem activate (c : Connected E) (s : Word n) (k : Fin n) (h : s≠emptyWord n) :
    Linked E s (set s k true) := by
  cases q : s k
  · have a : ∃ i, i≠k ∧ s i=true := by
      by_contra! b
      apply h
      funext i
      by_cases z : i=k
      · subst i; exact q
      simpa [emptyWord] using b i z
    exact Or.inr (fun U r => by rw [← targeted s k q]; exact exact_match c k s a U r)
  exact Or.inl (by rw [← q,unchanged])

def fill (D : Finset (Fin n)) (s : Word n) (k : Fin n) := if k∈D then true else s k

theorem reach_full (c : Connected E) (s : Word n) (h : s≠emptyWord n) :
    Linked E s (fun _ => true) := by
  have g (D : Finset (Fin n)) : Linked E s (fill D s) := by
    induction D using Finset.induction_on with
    | empty => exact Or.inl (by funext i; simp [fill])
    | @insert k D _ ih =>
      have q : fill D s ≠ emptyWord n := by
        intro eq
        apply h
        funext j
        have w := congrFun eq j
        by_cases u : j∈D
        · simp [fill,u,emptyWord] at w
        simpa [fill,u] using w
      have a : fill (insert k D) s = set (fill D s) k true := by
        funext i
        by_cases v : i=k
        · subst i; simp [fill]
        rw [away _ _ v]
        simp [fill,v]
      rw [a]
      exact ih.trans (activate c _ _ q)
  simpa [show fill univ s = (fun _ => true) by funext k; simp [fill]] using g univ

theorem any_pair (c : Connected E) {s t : Word n} (h : s≠emptyWord n)
    (j : t≠emptyWord n) (d : s≠t) : Freely E s t :=
  ((reach_full c s h).trans (reach_full c t j).symm).resolve_left d

end ClockFlow.TwoSite
