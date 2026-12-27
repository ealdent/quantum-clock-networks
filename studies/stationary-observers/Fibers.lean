import Std

/-!
Recognition of a local memory and full menu of choices from record supports.
No probabilities are assumed. A world is one possible joint record. If a
measure is used, W can be restricted to its support. The constructions make
no claims of independence of probabilities or observability of a context.
-/
namespace FiberRecognition

variable {W L P D : Type}

def Support (c : W → P) (r : W → L) (p : P) (a : L) : Prop :=
  ∃ w, c w = p ∧ r w = a

def Realized (c : W → P) (p : P) : Prop := ∃ w, c w = p

def BijOn (B : L → Prop) (x : L → D) : Prop :=
  (∀ d, ∃ a, B a ∧ x a = d) ∧
  (∀ a b, B a → B b → x a = x b → a = b)

def Blocks (c : W → P) (r : W → L) : Prop :=
  ∀ p q a, Support c r p a → Support c r q a → Support c r p = Support c r q

def Menu (c : W → P) (r : W → L) (D : Type) : Prop :=
  ∀ p, Realized c p → ∃ x : L → D, BijOn (Support c r p) x

/-- Local memory is the set of records that can occur in some context with a. -/
def memory (c : W → P) (r : W → L) (a b : L) : Prop :=
  ∃ p, Support c r p a ∧ Support c r p b

variable {c : W → P} {r : W → L}

/-- A shared record determines its entire support block. -/
theorem memory_eq (dis : Blocks c r) {p : P} {a : L} (ha : Support c r p a) :
    memory c r a = Support c r p := by
  funext b
  apply propext
  constructor
  · rintro ⟨q,hq,hb⟩
    rw [dis p q a ha hq]
    exact hb
  · exact fun hb => ⟨p,ha,hb⟩

theorem memory_local (dis : Blocks c r) (w : W) :
    memory c r (r w) = Support c r (c w) :=
  memory_eq dis ⟨w,rfl,rfl⟩

/-- A record is specified by its context memory and the choice label.
The last clause makes decoding unique from those two pieces alone, even
when different contexts have the same memory. -/
structure Code {M : Type} (c : W → P) (r : W → L)
    (m : L → M) (past : P → M) (x : L → D) : Prop where
  match_mem : ∀ w, m (r w) = past (c w)
  complete : ∀ p, Realized c p → ∀ d, ∃ w, c w = p ∧ x (r w) = d
  decode : ∀ w v, m (r w) = m (r v) → x (r w) = x (r v) → r w = r v

theorem recognize [Nonempty D] (dis : Blocks c r) (menu : Menu c r D) :
    ∃ x : L → D, Code c r (memory c r) (Support c r) x := by
  classical
  have all : ∀ B : L → Prop, ∃ x : L → D,
      (∃ p, Realized c p ∧ B = Support c r p) → BijOn B x := by
    intro B
    by_cases has : ∃ p, Realized c p ∧ B = Support c r p
    · obtain ⟨p,hp,rfl⟩ := has
      obtain ⟨x,hx⟩ := menu p hp
      exact ⟨x,fun _ => hx⟩
    · exact ⟨fun _ => Classical.choice (inferInstance : Nonempty D),fun h => False.elim (has h)⟩
  let table := fun B => Classical.choose (all B)
  let x := fun a => table (memory c r a) a
  have bij (p : P) (hp : Realized c p) : BijOn (Support c r p) x := by
    have b : BijOn (Support c r p) (table (Support c r p)) :=
      Classical.choose_spec (all _) ⟨p,hp,rfl⟩
    constructor
    · intro d
      obtain ⟨a,ha,eq⟩ := b.1 d
      exact ⟨a,ha,by unfold x; rw [memory_eq dis ha]; exact eq⟩
    · intro a z ha hz same
      unfold x at same
      rw [memory_eq dis ha, memory_eq dis hz] at same
      exact b.2 a z ha hz same
  refine ⟨x,memory_local dis,?_,?_⟩
  · intro p hp d
    obtain ⟨a,⟨w,hw,rfl⟩,eq⟩ := (bij p hp).1 d
    exact ⟨w,hw,eq⟩
  · intro w v same eq
    rw [memory_local dis w,memory_local dis v] at same
    apply (bij (c w) ⟨w,rfl⟩).2 _ _ ⟨w,rfl,rfl⟩ _ eq
    rw [same]
    exact ⟨v,rfl,rfl⟩

variable {M : Type} {m : L → M} {past : P → M} {x : L → D}

theorem block_memory (h : Code c r m past x) {p : P} {a : L}
    (ha : Support c r p a) : m a = past p := by
  obtain ⟨w,rfl,rfl⟩ := ha
  exact h.match_mem w

theorem block_exact (h : Code c r m past x) {p : P} (hp : Realized c p) (a : L) :
    Support c r p a ↔ (∃ w, r w = a) ∧ m a = past p := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨⟨w,rfl⟩,h.match_mem w⟩
  · rintro ⟨⟨w,rfl⟩,mem⟩
    obtain ⟨v,hv,eq⟩ := h.complete p hp (x (r w))
    exact ⟨v,hv,h.decode v w (by rw [h.match_mem,hv,mem]) eq⟩

theorem blocks_of_code (h : Code c r m past x) : Blocks c r := by
  intro p q a hp hq
  have h1 := block_memory h hp
  have h2 := block_memory h hq
  obtain ⟨u,hu,_⟩ := hp
  obtain ⟨v,hv,_⟩ := hq
  funext b
  apply propext
  rw [block_exact h ⟨u,hu⟩,block_exact h ⟨v,hv⟩,← h1,← h2]

theorem bij_of_code (h : Code c r m past x) (p : P) (hp : Realized c p) :
    BijOn (Support c r p) x := by
  constructor
  · intro d
    obtain ⟨w,hw,eq⟩ := h.complete p hp d
    exact ⟨_,⟨w,hw,rfl⟩,eq⟩
  · rintro a b ⟨w,hw,rfl⟩ ⟨v,hv,rfl⟩ same
    exact h.decode w v (by rw [h.match_mem,h.match_mem,hw,hv]) same

theorem recognition_iff [Nonempty D] :
    (Blocks c r ∧ Menu c r D) ↔
    ∃ (m : L → L → Prop) (past : P → L → Prop) (x : L → D), Code c r m past x := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨label,h⟩ := recognize a b
    exact ⟨_,_,label,h⟩
  · rintro ⟨_,_,_,h⟩
    exact ⟨blocks_of_code h,fun p hp => ⟨_,bij_of_code h p hp⟩⟩

/- Global reconstruction with a latest-first listing. Context equivalence
is exactly agreement of all earlier records. No unique-world assumption
is needed. Different worlds can give identical complete records. -/
section Ordered
variable {I : Type} {C A B : I → Type}
variable (ctx : (i : I) → W → C i) (rec : (i : I) → W → A i)
variable (label : (i : I) → A i → B i)

def Ordered : List I → Prop
  | [] => True
  | i :: L => (∀ w v, ctx i w = ctx i v ↔ ∀ j ∈ L, rec j w = rec j v) ∧ Ordered L

def Valid : Prop :=
  ∀ i p, Realized (ctx i) p → BijOn (Support (ctx i) (rec i) p) (label i)

theorem all_words [Nonempty W] (good : Valid ctx rec label)
    (L : List I) (order : Ordered ctx rec L) (word : (i : I) → B i) :
    ∃ w : W, ∀ i ∈ L, label i (rec i w) = word i := by
  induction L with
  | nil => exact ⟨Classical.choice (inferInstance : Nonempty W),by simp⟩
  | cons i L ih =>
    rw [Ordered] at order
    obtain ⟨w,hw⟩ := ih order.2
    obtain ⟨a,⟨v,hv,rfl⟩,ev⟩ := (good i (ctx i w) ⟨w,rfl⟩).1 (word i)
    refine ⟨v,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨ev,fun j hj => (congrArg (label j) ((order.1 v w).mp hv j hj)).trans (hw j hj)⟩

theorem unique_records (good : Valid ctx rec label)
    (L : List I) (order : Ordered ctx rec L) (w v : W)
    (eq : ∀ i ∈ L, label i (rec i w) = label i (rec i v)) :
    ∀ i ∈ L, rec i w = rec i v := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [Ordered] at order
    rw [List.forall_mem_cons] at eq ⊢
    have earlier := ih order.2 eq.2
    have same := (order.1 w v).mpr earlier
    exact ⟨(good i (ctx i v) ⟨v,rfl⟩).2 _ _ ⟨w,same,rfl⟩ ⟨v,rfl,rfl⟩ eq.1, earlier⟩

theorem reconstruct [Nonempty W] [∀ i, Nonempty (B i)]
    (L : List I) (cover : ∀ i, i ∈ L) (order : Ordered ctx rec L)
    (tests : ∀ i, Blocks (ctx i) (rec i) ∧ Menu (ctx i) (rec i) (B i)) :
    ∃ X : (i : I) → A i → B i,
      (∀ i, Code (ctx i) (rec i) (memory (ctx i) (rec i))
        (Support (ctx i) (rec i)) (X i)) ∧
      (∀ word : (i : I) → B i, ∃ w : W, ∀ i, X i (rec i w) = word i) ∧
      (∀ w v : W, (∀ i, X i (rec i w) = X i (rec i v)) → ∀ i, rec i w = rec i v) := by
  let X := fun i => Classical.choose (recognize (tests i).1 (tests i).2)
  have hx (i : I) : Code (ctx i) (rec i) (memory (ctx i) (rec i))
      (Support (ctx i) (rec i)) (X i) :=
    Classical.choose_spec (recognize (tests i).1 (tests i).2)
  have good : Valid ctx rec X := fun i => bij_of_code (hx i)
  refine ⟨X,hx,?_,?_⟩
  · intro word
    obtain ⟨w,hw⟩ := all_words ctx rec X good L order word
    exact ⟨w,fun i => hw i (cover i)⟩
  · intro w v eq i
    exact unique_records ctx rec X good L order w v (fun j _ => eq j) i (cover i)

end Ordered
#print axioms memory_eq
#print axioms memory_local
#print axioms recognize
#print axioms block_memory
#print axioms block_exact
#print axioms blocks_of_code
#print axioms bij_of_code
#print axioms recognition_iff
#print axioms all_words
#print axioms unique_records
#print axioms reconstruct
end FiberRecognition
