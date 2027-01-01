import ClockFlow.Resonance

/-! Exact closed-loop solution criterion, valid for noncommuting payloads.
The reference is included in the product. The theorem never assumes a start. -/
noncomputable section
namespace ClockFlow
variable {P E : Type*}

def run (U : P → E → E) : List P → E → E
  | [], u => u
  | i :: t, u => run U t (U i u)

theorem run_append (U : P → E → E) (l t : List P) (u : E) :
    run U (l ++ t) u = run U t (run U l u) := by
  induction l generalizing u <;> simp_all [run]

theorem run_injective {U : P → E → E} (h : ∀ i, Function.Injective (U i)) (l : List P) :
    Function.Injective (run U l) := by
  induction l with
  | nil => exact Function.injective_id
  | cons i l ih => exact ih.comp (h i)

def Wire (front back : P → E → E) (X : P → E) : List P → E → E → Prop
  | [], u, v => v = u
  | i :: l, u, v => front i (X i) = u ∧ Wire front back X l (back i (X i)) v

section Wire
variable {front back U : P → E → E} {X Y : P → E} {l : List P} {u v v' : E}

theorem Wire.congr (h : Wire front back X l u v)
    (e : ∀ i ∈ l, X i = Y i) : Wire front back Y l u v := by
  induction l generalizing u with
  | nil => exact h
  | cons i t ih =>
    rw [Wire] at h ⊢
    rw [← e i (by simp)]
    exact ⟨h.1, ih h.2 (fun j hj => e j (List.mem_cons_of_mem _ hj))⟩

theorem Wire.unique (h : Wire front back X l u v) (k : Wire front back Y l u v')
    (inj : ∀ i, Function.Injective (front i)) :
    ∀ i ∈ l, X i = Y i := by
  induction l generalizing u with
  | nil => simp
  | cons i t ih =>
    rw [Wire] at h k
    have ei := inj i (h.1.trans k.1.symm)
    rw [← ei] at k
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact ei
    · exact ih h.2 k.2 j hj'

theorem Wire.product (h : Wire front back X l u v)
    (gate : ∀ i x, U i (front i x) = back i x) : run U l u = v := by
  induction l generalizing u with
  | nil => exact h.symm
  | cons i t ih =>
    rw [Wire] at h
    rw [run, ← h.1, gate]
    exact ih h.2

theorem realize (simple : l.Nodup) (onto : ∀ i, Function.Surjective (front i))
    (gate : ∀ i x, U i (front i x) = back i x) (u : E) :
    ∃ X, Wire front back X l u (run U l u) := by
  classical
  induction l generalizing u with
  | nil => exact ⟨fun _ => u, rfl⟩
  | cons i t ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp simple
    obtain ⟨x,hx⟩ := onto i u
    obtain ⟨X,hX⟩ := ih nd (U i u)
    refine ⟨Function.update X i x, ?_⟩
    rw [Wire, run, Function.update_self, ← gate, hx]
    refine ⟨rfl, hX.congr ?_⟩
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact notin hj
    rw [Function.update_of_ne ne]

theorem closes_iff (simple : l.Nodup) (onto : ∀ i, Function.Surjective (front i))
    (gate : ∀ i x, U i (front i x) = back i x) {a b V : E → E}
    (ref_onto : Function.Surjective a) (ref_gate : ∀ x, V (a x) = b x) (u : E) :
    (∃ o X, a o = u ∧ Wire front back X l (b o) (a o)) ↔ run U l (V u) = u := by
  constructor
  · rintro ⟨o,X,rfl,h⟩
    rw [ref_gate]
    exact h.product gate
  · intro h
    obtain ⟨o,rfl⟩ := ref_onto u
    obtain ⟨X,hX⟩ := realize simple onto gate (V (a o))
    rw [h, ref_gate] at hX
    exact ⟨o,X,rfl,hX⟩
end Wire

variable [AddCommGroup E] [Module ℂ E]

theorem links_wire (c : ℂ) (x w : P → E → E) (X : P → E) (l : List P) (u v : E) :
    Links c (fun i => x i (X i)) (fun i => w i (X i)) l u v ↔
    Wire (fun i y => x i y - c • w i y) (fun i y => x i y + c • w i y) X l u v := by
  induction l generalizing u with
  | nil => rfl
  | cons i t ih => simp only [Links, Wire, ih]

/-- For any local contact functions, conditional on a solution, the listed
order already suffices. No linearity, locality in an ambient geometry or
choice of gate commutation relations enters the algebraic equivalence. -/
theorem wire_iff [Fintype P] [DecidableEq P] {A L : Matrix P P ℂ} {c h : ℂ}
    (ha : A * L = 1) (hl : L * A = 1) {l : List P}
    (line : Line (center (solo L) h) c l) (hc : c ≠ 0)
    (T : P → E → E) (To : E → E) (o : E) (X : P → E) :
    Closed A o X (To o) (fun i => T i (X i)) ↔
    Wire (fun i y => y + (L i i - h) • T i y - c • T i y)
         (fun i y => y + (L i i - h) • T i y + c • T i y)
         X l (o + h • To o + c • To o) (o + h • To o - c • To o) := by
  rw [calibrate ha hl h, line.ring hc]
  exact links_wire c (fun i y => y + (L i i - h) • T i y) T X l _ _

end ClockFlow
