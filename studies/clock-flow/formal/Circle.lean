import ClockFlow.Resonance

/-! Treat the reference as an ordinary site. Rotation of the cut is a
logical equivalence. No beginning or prepared payload is assumed. -/
noncomputable section
namespace ClockFlow
variable {P Q E : Type*} [AddCommGroup E] [Module ℂ E]
  {c : ℂ} {d : P → ℂ} {X w : P → E} {s t l : List P}

def Around (c : ℂ) (d : P → ℂ) (X w : P → E) (l : List P) : Prop :=
  ∃ u, Links c (fun i => X i + d i • w i) w l u u

theorem links_append (x w : P → E) (s t : List P) (u v : E) :
    Links c x w (s ++ t) u v ↔ ∃ y, Links c x w s u y ∧ Links c x w t y v := by
  induction s generalizing u with
  | nil => simp [Links]
  | cons i s ih =>
    simp only [List.cons_append, Links, ih]
    constructor
    · rintro ⟨h,y,k,r⟩
      exact ⟨y,⟨h,k⟩,r⟩
    · rintro ⟨y,⟨h,k⟩,r⟩
      exact ⟨h,y,k,r⟩

theorem Around.rotate (h : Around c d X w (s ++ t)) : Around c d X w (t ++ s) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,h1,h2⟩ := (links_append _ _ _ _ _ _).mp h
  exact ⟨v,(links_append _ _ _ _ _ _).mpr ⟨u,h2,h1⟩⟩

theorem links_map (x w : Q → E) (f : P → Q) (l : List P) (u v : E) :
    Links c x w (l.map f) u v ↔ Links c (fun i => x (f i)) (fun i => w (f i)) l u v := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, Links, ih]

def calib (L : Matrix P P ℂ) (h : ℂ) (v : Option P) : ℂ :=
  v.elim h (fun i => L i i - h)

theorem Line.around [Fintype P] [DecidableEq P] {A L : Matrix P P ℂ} {h : ℂ}
    (line : Line (center (solo L) h) c l)
    (ha : A * L = 1) (hl : L * A = 1) (nc : c ≠ 0) (X w : Option P → E) :
    Closed A (X none) (fun i => X (some i)) (w none) (fun i => w (some i)) ↔
      Around c (calib L h) X w (none :: l.map some) := by
  rw [calibrate ha hl h, line.ring nc]
  unfold Around
  simp only [Links, links_map, calib, exists_eq_left']
  rfl

theorem Line.covers_all {K : Matrix P P ℂ} (line : Line K c l)
    (i : Option P) : i ∈ none :: l.map some := by
  cases i <;> simp [line.covers]

theorem Line.length [Fintype P] {K : Matrix P P ℂ} (line : Line K c l) :
    l.length = Fintype.card P := by
  classical
  have he : l.toFinset = Finset.univ := by ext; simp [line.covers]
  rw [← List.toFinset_card_of_nodup line.nodup, he, Finset.card_univ]

theorem calib_real {L : Matrix P P ℂ} {h : ℂ} (herm : L.IsHermitian) (hh : star h = h)
    (i : Option P) : star (calib L h i) = calib L h i := by
  cases i with
  | none => exact hh
  | some i =>
    change star (L i i - h) = L i i - h
    rw [star_sub, herm.apply, hh]

/-- The algebraic load that balances the bare Hermitian matrix, including
the reference row. The load equals minus H applied to X. -/
def load [Fintype P] (A : Matrix P P ℂ) (X : Option P → E) : Option P → E
  | none => ∑ i, current A (X none) (fun j => X (some j)) i
  | some i => -current A (X none) (fun j => X (some j)) i

theorem load_iff [Fintype P] (A : Matrix P P ℂ) (X w : Option P → E) :
    Closed A (X none) (fun i => X (some i)) (w none) (fun i => w (some i)) ↔
      w = load A X := by
  constructor
  · rintro ⟨ho,hx⟩
    funext i
    cases i with
    | none => exact neg_add_eq_zero.mp ho |>.symm
    | some i => exact eq_neg_of_add_eq_zero_right (congrFun hx i)
  · rintro rfl
    exact ⟨neg_add_cancel _, add_neg_cancel _⟩

theorem Line.all_loads [Fintype P] [DecidableEq P] {A L : Matrix P P ℂ} {h : ℂ}
    (line : Line (center (solo L) h) c l)
    (ha : A * L = 1) (hl : L * A = 1) (nc : c ≠ 0) (X : Option P → E) :
    Around c (calib L h) X (load A X) (none :: l.map some) :=
  (line.around ha hl nc _ _).mp ((load_iff _ _ _).mpr rfl)

end ClockFlow
