import ClockFlow.WordProduct

/-! Sufficient operations for every matrix unit consistent with
inclusion. Each local factor is a branch of a complete legal channel. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset Cells
variable {n : ℕ}

inductive Built (n : ℕ) : Op (2^n) → Prop
  | one : Built n 1
  | attach {V : Op (2^n)} (k : Fin n) (K : Bool → Qubit) (u : Bool)
      (h : Complete K) (g : ∀ a, Preserves (onSite k (K a))) (base : Built n V) :
      Built n (onSite k (K u)*V)

theorem built_respects {V : Op (2^n)} (h : Built n V) : Respects V := by
  induction h with
  | one => exact respects_one n
  | attach k K u _ g _ ih =>
    exact respects_mul (fun t s v => (single_site_order k (K u) s t (g u) v).1) ih

def aim (x y b : Bool) := if b=x then y else true

theorem aim_preserves (k : Fin n) (x y : Bool) (h : x=true → y=true) (a : Bool) :
    Preserves (onSite k (reset (aim x y) a)) := by
  rw [local_preserves]
  cases x <;> cases y <;> simp_all [reset,aim]

theorem aim_action (k : Fin n) (x y : Bool) (s : Register n) :
    onSite k (reset (aim x y) x) *ᵥ word s =
    if s k=x then word (Function.update s k y) else 0 := by
  funext i
  rw [word_action]
  cases x <;> cases y <;> cases e : s k <;> simp [reset,aim]

def splice (D : Finset (Fin n)) (t s : Register n) (k : Fin n) :=
  if k ∈ D then t k else s k

theorem partial_unit (s t : Register n) (h : Keeps s t) (D : Finset (Fin n)) :
    ∃ V, Built n V ∧ ∀ r : Register n, V *ᵥ word r =
      if ∀ k ∈ D, r k=s k then word (splice D t r) else 0 := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨1,Built.one,fun r => ?_⟩
    simp [show splice ∅ t r=r from by funext k; simp [splice]]
  | @insert k D z ih =>
    obtain ⟨U,b,w⟩ := ih
    refine ⟨_,Built.attach k (reset (aim (s k) (t k))) (s k) (channel _)
        (aim_preserves k _ _ (h k)) b,?_⟩
    intro r
    have a : splice D t r k=r k := if_neg z
    have e : Function.update (splice D t r) k (t k) = splice (insert k D) t r := by
      funext j
      by_cases d : j=k
      · subst j; simp [splice]
      simp [splice,d]
    rw [← mulVec_mulVec,w]
    simp only [forall_mem_insert]
    by_cases u : ∀ j ∈ D, r j=s j
    · rw [if_pos u,aim_action,a,e]
      by_cases l : r k=s k
      · rw [if_pos l,if_pos ⟨l,u⟩]
      rw [if_neg l,if_neg (fun p => l p.1)]
    simp [u]

theorem matrix_unit (s t : Register n) (h : Keeps s t) :
    ∃ V, Built n V ∧ ∀ r : Register n, V *ᵥ word r = if r=s then word t else 0 := by
  obtain ⟨V,g,e⟩ := partial_unit s t h univ
  refine ⟨V,g,fun r => ?_⟩
  have a : splice univ t r=t := by funext k; simp [splice]
  simpa [a,funext_iff] using e r

theorem exact_reach (s t : Register n) :
    Keeps s t ↔ ∃ V, Built n V ∧ V *ᵥ word s = word t := by
  constructor
  · intro h
    obtain ⟨V,b,w⟩ := matrix_unit s t h
    exact ⟨V,b,by simpa using w s⟩
  rintro ⟨V,b,e⟩
  apply built_respects b t s
  rw [entry,e,word_dual,if_pos rfl]
  exact pow_ne_zero _ (by norm_num)

end ClockFlow.Rungs
