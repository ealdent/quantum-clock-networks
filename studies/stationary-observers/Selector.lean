import Std

/-!
Sharp example for the finite collision bound, without imports from
Conflict.lean. There are n ring sites and one additional selector site.
The selector has constant memory and records the freely chosen label c.
Every ring site j records a pair of its memory and a free bit x_j.
Its memory reads the preceding bit only if that bit's site was selected.
All choices form a Cartesian product.

For n ≥ 2, a collision exists at m trials if and only if n ≤ m.
-/
namespace Selector
variable {V T : Type} [DecidableEq V]

abbrev Menu (V : Type) := V × (V → Bool)

def bit (pred : V → V) (i : V) (a : Menu V) :=
  if a.1 = pred i then a.2 (pred i) else false

def memory (pred : V → V) : Option V → Menu V → Bool
  | none, _ => false
  | some i, a => bit pred i a

def record (pred : V → V) : Option V → Menu V → Sum V (Bool × Bool)
  | none, a => .inl a.1
  | some i, a => .inr (bit pred i a, a.2 i)

def Exclusive (pred : V → V) (i : Option V) (a b : T → Menu V) :=
  (∀ t, memory pred i (a t) = memory pred i (b t)) ∧
    ∃ t, record pred i (a t) ≠ record pred i (b t)

def Collision (pred : V → V) (a b : T → Menu V) :=
  a ≠ b ∧ ∀ i, ¬ Exclusive pred i a b

def Connected (pred : V → V) :=
  ∀ S : V → Prop, (∃ i, S i) → (∀ i, S i → S (pred i)) → ∀ i, S i

variable {pred : V → V}

theorem covers (conn : Connected pred) {a b : T → Menu V}
    (hit : Collision pred a b) : ∀ j, ∃ t, (a t).1 = pred j := by
  have same (t : T) : (a t).1 = (b t).1 := by
    apply Classical.byContradiction
    intro diff
    exact hit.2 none ⟨fun _ => rfl,t,fun eq => diff (Sum.inl.inj eq)⟩
  let S := fun j => ∃ t, (a t).2 j ≠ (b t).2 j
  have seed : ∃ i, S i := by
    apply Classical.byContradiction
    intro no
    apply hit.1
    funext t
    exact Prod.ext (same t) (funext fun i => Classical.byContradiction fun d => no ⟨i,t,d⟩)
  have step (j) (changed : S j) : S (pred j) ∧ ∃ t, (a t).1 = pred j := by
    obtain ⟨u,hu⟩ := changed
    have recDiff : record pred (some j) (a u) ≠ record pred (some j) (b u) :=
      fun eq => hu (congrArg Prod.snd (Sum.inr.inj eq))
    have existsDiff : ∃ t, bit pred j (a t) ≠ bit pred j (b t) := by
      apply Classical.byContradiction
      intro no
      exact hit.2 (some j) ⟨fun t => Classical.byContradiction fun d => no ⟨t,d⟩,u,recDiff⟩
    obtain ⟨t,diff⟩ := existsDiff
    by_cases h : (a t).1 = pred j
    · exact ⟨⟨t,by simpa [bit,← same t,h] using diff⟩,t,h⟩
    · simp [bit,← same t,h] at diff
  exact fun j => (step j (conn S seed (fun i hi => (step i hi).1) j)).2

theorem witness (pred : V → V) (f : T → V) (first : T) (onto : ∀ i, ∃ t, f t = i) :
    ∃ a b : T → Menu V, Collision pred a b := by
  let a (t : T) : Menu V := (f t, fun _ => false)
  let b (t : T) : Menu V := (f t, fun _ => true)
  refine ⟨a,b,?_,?_⟩
  · intro eq
    have wrong : false = true := congrFun (congrArg Prod.snd (congrFun eq first)) (f first)
    contradiction
  · rintro (_|i) ⟨same,t,diff⟩
    · exact diff rfl
    · obtain ⟨u,hu⟩ := onto (pred i)
      have wrong := same u
      simp [memory,bit,a,b,hu] at wrong

section FiniteRing
variable {n m : Nat}

def prior (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩

def advance (i : Fin n) : Fin n :=
  ⟨if i.val+1 = n then 0 else i.val+1,by split <;> omega⟩

theorem prior_advance (i : Fin n) : prior (advance i) = i := by
  apply Fin.ext
  simp only [prior,advance]
  split <;> split <;> omega

theorem advance_prior (i : Fin n) : advance (prior i) = i := by
  apply Fin.ext
  simp only [prior,advance]
  split <;> split <;> omega

theorem no_loop (large : 2 ≤ n) (i : Fin n) : i ≠ prior i := by
  rw [Ne,Fin.ext_iff]
  simp only [prior]
  split <;> omega

theorem connected (n : Nat) : Connected (@prior n) := by
  intro S ne step
  obtain ⟨i,hi⟩ := ne
  have descend (x y : Fin n) (hx : S x) (h : y.val ≤ x.val) : S y := by
    suffices aux : ∀ k, ∀ z : Fin n, z.val ≤ k → S z → y.val ≤ z.val → S y from
      aux x.val x (Nat.le_refl _) hx h
    intro k
    induction k with
    | zero =>
      intro z hz sz yz
      exact (Fin.ext (show z.val = y.val by omega)) ▸ sz
    | succ k ih =>
      intro z hz sz yz
      by_cases eq : z.val = y.val
      · exact (Fin.ext eq) ▸ sz
      · apply ih (prior z) _ (step z sz)
        all_goals simp only [prior]; split <;> omega
  have bottom : S ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := descend i _ hi (Nat.zero_le _)
  intro j
  exact descend _ j (step _ bottom) (by simp [prior]; omega)

theorem length_cover {L U : List Nat} (nd : L.Nodup) (sub : L ⊆ U) :
    L.length ≤ U.length := by
  induction L generalizing U with
  | nil => simp
  | cons i t ih =>
    have mem := sub (show i ∈ i::t by simp)
    have rest : t ⊆ U.erase i := by
      intro j hj
      have ne : j ≠ i := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hj))
    have h := ih (List.nodup_cons.mp nd).2 rest
    rw [List.length_erase_of_mem mem] at h
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem onto_count (f : Fin m → Fin n) (onto : ∀ i, ∃ t, f t = i) : n ≤ m := by
  have sub : List.range n ⊆ (List.finRange m).map (fun t => (f t).val) := by
    intro i hi
    obtain ⟨t,ht⟩ := onto ⟨i,List.mem_range.mp hi⟩
    refine List.mem_map.mpr ⟨t,?_,by simp [ht]⟩
    exact List.mem_iff_getElem.mpr ⟨t.val,by simp,by rw [List.getElem_finRange]; rfl⟩
  simpa using length_cover List.nodup_range sub

theorem lower {a b : Fin m → Menu (Fin n)} (hit : Collision prior a b) : n ≤ m := by
  apply onto_count (fun t => (a t).1)
  intro i
  simpa only [prior_advance] using covers (connected n) hit (advance i)

theorem threshold (large : 2 ≤ n) :
    (∃ a b : Fin m → Menu (Fin n), Collision prior a b) ↔ n ≤ m := by
  constructor
  · rintro ⟨_,_,hit⟩
    exact lower hit
  · intro enough
    let f (i : Fin m) : Fin n := if h : i.val < n then ⟨i.val,h⟩ else ⟨0,by omega⟩
    apply witness prior f ⟨0,by omega⟩
    intro i
    exact ⟨⟨i.val,by omega⟩,by simp [f]⟩

theorem single (large : 2 ≤ n) (a b : Menu (Fin n)) (diff : a ≠ b) :
    ∃ i, Exclusive prior i (fun _ : Fin 1 => a) (fun _ => b) := by
  apply Classical.byContradiction
  intro no
  have hit : Collision prior (fun _ : Fin 1 => a) (fun _ => b) :=
    ⟨fun eq => diff (congrFun eq 0),fun i ex => no ⟨i,ex⟩⟩
  have := lower hit
  omega

end FiniteRing
#print axioms covers
#print axioms witness
#print axioms prior_advance
#print axioms advance_prior
#print axioms no_loop
#print axioms connected
#print axioms length_cover
#print axioms onto_count
#print axioms lower
#print axioms threshold
#print axioms single
end Selector
