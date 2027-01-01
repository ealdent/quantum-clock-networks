import ClockFlow.PairCombine

/-! Exact matches to arbitrary nonempty assignments of the other sites.
A negative control is obtained by cancelling the part with the bit set. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Cells Rungs
variable {n : ℕ} {E : Links n}

def ones (S : Finset (Fin n)) (s : Word n) := decide (∀ i ∈ S, s i=true)
def pattern (S T : Finset (Fin n)) (s : Word n) := ones S s && decide (∀ i ∈ T, s i=false)

theorem ones_insert (S : Finset (Fin n)) (i : Fin n) :
    ones (insert i S) = fun s => s i && ones S s := by
  funext s
  simp [ones]

theorem ones_omit {k : Fin n} {S : Finset (Fin n)} (a : k ∉ S) : Omits k (ones S) := by
  intro s b
  have h (i : Fin n) (m : i ∈ S) : set s k b i = s i :=
    away _ _ (fun e => a (e ▸ m))
  simp +contextual [ones,h]

theorem positive_pattern (c : Connected E) (S : Finset (Fin n)) (p : S.Nonempty)
    (k : Fin n) (z : k ∉ S) : AnyGate E k (ones S) := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp at p
  | @insert i S a ih =>
    obtain ⟨d,u⟩ := show k ≠ i ∧ k ∉ S by simpa using z
    rcases S.eq_empty_or_nonempty with t|q
    · subst S
      have w : ones (insert i ∅) = readAt i := by funext s; simp [ones,readAt]
      rw [w]
      exact fun U r => route_control (Ne.symm d) (c _ _) U r
    rw [ones_insert]
    exact add_control c (Ne.symm d) (ones_omit a) (ones_omit u) (ih q i a) (ih q k u)

theorem cancel {k : Fin n} {f g : Word n → Bool} (o : Omits k g)
    (a : ∀ s, g s=true → f s=true)
    (p : AnyGate E k f) (q : AnyGate E k g) : AnyGate E k (fun s => f s && !g s) := by
  intro U r
  have w := (p _ r).mul (q _ (rev_adjoint r))
  unfold gate at w ⊢
  rw [block_mul _ _ (qualified o _)] at w
  convert w using 2
  funext s
  dsimp only
  cases e : g s
  · simp
  simp [a s e,r.2]

theorem omit_pattern {k : Fin n} {S T : Finset (Fin n)}
    (u : k ∉ S) (v : k ∉ T) : Omits k (pattern S T) := by
  intro s b
  have h (i : Fin n) (m : i ∈ T) : set s k b i = s i :=
    away _ _ (fun e => v (e ▸ m))
  simp +contextual [pattern,ones_omit u s b,h]

theorem select (c : Connected E) (k : Fin n) (S T : Finset (Fin n))
    (a : S.Nonempty) (u : k ∉ S) (v : k ∉ T) : AnyGate E k (pattern S T) := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    have w : pattern S ∅ = ones S := by funext s; simp [pattern]
    rw [w]; exact positive_pattern c S a k u
  | @insert i T _ ih =>
    obtain ⟨d,b⟩ := show k ≠ i ∧ k ∉ T by simpa using v
    have e : k ∉ insert i S := by simp [d,u]
    have h : pattern S (insert i T) =
        fun s => pattern S T s && !pattern (insert i S) T s := by
      funext s
      simp only [pattern,ones_insert,forall_mem_insert]
      cases s i <;> cases ones S s <;> simp
    rw [h]
    refine cancel (omit_pattern e b) ?_ (ih S a u b) (ih _ (insert_nonempty _ _) e b)
    intro s
    simp only [pattern,ones_insert,Bool.and_eq_true]
    exact fun ⟨⟨_,x⟩,y⟩ => ⟨x,y⟩

end ClockFlow.TwoSite
