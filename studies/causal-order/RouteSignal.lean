import Init
/-!
Exact cut witness for classical experiments on an arbitrary ensemble of routes.
A member of D copies the arriving bit. A non-member outputs a chosen constant.
The OR of recorded bits is 1 exactly on routes violating the cut, if non-members
choose 1. The same proof gives invariance for every deterministic transducer
with the same local functions on D on all cut-respecting routes.
-/
namespace RouteSignal

universe u v w
variable {E : Type u} {S : Type v} {Y : Type w}
variable (d : E → Bool)

def inside : List E → Bool
  | [] => false
  | a :: t => d a || inside t

/-- A visit outside D occurs before some visit inside. -/
def bad : List E → Bool
  | [] => false
  | a :: t => if d a then bad t else inside d t

def detect (choice : Bool) : Bool → List E → Bool
  | _, [] => false
  | bit, a :: t =>
    if d a then bit || detect choice bit t else detect choice choice t

theorem hot (p : List E) : detect d true true p = inside d p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases e : d a <;> simp [detect, inside, e, ih]

theorem witness (p : List E) : detect d true false p = bad d p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases e : d a <;> simp [detect, bad, e, ih, hot]

theorem baseline (p : List E) : detect d false false p = false := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases e : d a <;> simp [detect, e, ih]

/-- Explicit combinatorial characterization of a bad route. -/
def inversion (p : List E) :=
  ∃ l a m b r, p = l ++ a :: (m ++ b :: r) ∧ d a = false ∧ d b = true

theorem inside_iff (p : List E) :
    inside d p = true ↔ ∃ x ∈ p, d x = true := by
  induction p with
  | nil => simp [inside]
  | cons x t ih =>
    simp only [inside, Bool.or_eq_true, ih]
    constructor
    · rintro (q|⟨z,h,f⟩)
      · exact ⟨x,.head _,q⟩
      · exact ⟨z,.tail _ h,f⟩
    · rintro ⟨z,m,q⟩
      cases m with
      | head => exact Or.inl q
      | tail _ h => exact Or.inr ⟨z,h,q⟩

theorem bad_iff (p : List E) : bad d p = true ↔ inversion d p := by
  constructor
  · induction p with
    | nil => intro z; cases z
    | cons a t ih =>
      intro z
      cases h : d a with
      | false =>
        have y : inside d t = true := by simpa only [bad, h, Bool.false_eq_true, if_false] using z
        obtain ⟨b,m,hb⟩ := (inside_iff d t).mp y
        obtain ⟨l,r,eq⟩ := List.append_of_mem m
        exact ⟨[],a,l,b,r,congrArg (List.cons a) eq,h,hb⟩
      | true =>
        have y : bad d t = true := by simpa only [bad, h, if_true] using z
        obtain ⟨l,c,w,b,r,eq,hc,hb⟩ := ih y
        exact ⟨a::l,c,w,b,r,congrArg (List.cons a) eq,hc,hb⟩
  · rintro ⟨l,a,m,b,r,rfl,ha,hb⟩
    induction l with
    | nil =>
      have hi := (inside_iff d (m ++ b :: r)).mpr ⟨b,List.mem_append_right m (.head _),hb⟩
      simpa [bad,ha] using hi
    | cons x l ih =>
      have hi := (inside_iff d (l ++ a :: (m ++ b :: r))).mpr
        ⟨b,List.mem_append_right l (.tail a (List.mem_append_right m (.head _))),hb⟩
      cases e : d x <;> simp [bad,e,ih,hi]

def traceD (f : E → S → S × Y) : S → List E → List Y
  | _, [] => []
  | s, a :: t =>
    let rest := traceD f (f a s).1 t
    if d a then (f a s).2 :: rest else rest

theorem unseen (f : E → S → S × Y) (s : S) (p : List E) (h : inside d p = false) :
    traceD d f s p = [] := by
  induction p generalizing s with
  | nil => rfl
  | cons a t ih =>
    cases e : d a with
    | true => simp [inside,e] at h
    | false =>
      have ht : inside d t = false := by simpa [inside,e] using h
      simpa [traceD,e] using ih (f a s).1 ht

theorem independent (f g : E → S → S × Y) (same : ∀ a, d a = true → f a = g a)
    (s : S) (p : List E) (h : bad d p = false) :
    traceD d f s p = traceD d g s p := by
  induction p generalizing s with
  | nil => rfl
  | cons a t ih =>
    cases e : d a with
    | true =>
      have ht : bad d t = false := by simpa [bad,e] using h
      simp only [traceD,e,if_true,same a e,ih (g a s).1 ht]
    | false =>
      have ht : inside d t = false := by simpa [bad,e] using h
      simp [traceD,e,unseen d f _ t ht,unseen d g _ t ht]

def tally (pred : List E → Bool) : List (List E) → Nat
  | [] => 0
  | p :: ps => (pred p).toNat + tally pred ps

theorem full_count (ps : List (List E)) :
    tally (detect d true false) ps = tally (bad d) ps ∧
    tally (detect d false false) ps = 0 := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    constructor
    · simp only [tally, witness, ih.1]
    · simpa [tally,baseline] using ih.2

#print axioms hot
#print axioms witness
#print axioms baseline
#print axioms inside_iff
#print axioms bad_iff
#print axioms unseen
#print axioms independent
#print axioms full_count
end RouteSignal
