import Init

/-!
The direction carried by binary records, symmetry of an order inference
rule, and the information cost of telling two directions apart.

The implications below refer to classical support in a chosen record basis.
There is no assumption that an implication is an intervention or a clock.
-/
namespace Orientation

section Polarity

variable {E : Type} (S : (E → Bool) → Prop)

/-- Entry y being filled always requires x to be filled. -/
def before (x y : E) : Prop :=
  ∀ r, S r → r y = true → r x = true

/-- Reinterpret true and false independently at each site selected by f. -/
def decoded (f : E → Bool) (x y : E) : Prop :=
  ∀ r, S r → (r y ^^ f y) = true → (r x ^^ f x) = true

/-- Both uniformly blank and uniformly filled readings are possible. -/
def boundaries : Prop :=
  S (fun _ => false) ∧ S (fun _ => true)

/-- Under the proposed new polarity f, blank and full are possible too. -/
def allowed (f : E → Bool) : Prop :=
  S f ∧ S (fun x => !(f x))

/-- Every downset of the extracted relation is present. -/
def completeSupport : Prop :=
  ∀ r : E → Bool, (∀ x y, before S x y → r y = true → r x = true) → S r

/-- Constancy along every edge of the undirected comparability graph. -/
def coherent (f : E → Bool) : Prop :=
  ∀ x y, before S x y → f x = f y

theorem all_flips_reverse (x y : E) :
    decoded S (fun _ => true) x y ↔ before S y x := by
  constructor
  · intro h r hr hx
    have hh := h r hr
    cases hy : r y with
    | true => rfl
    | false =>
      rw [hx, hy] at hh
      exact False.elim (Bool.noConfusion (hh rfl))
  · intro h r hr hy
    cases hx : r x with
    | false => rfl
    | true =>
      have hh := h r hr hx
      rw [hh] at hy
      exact False.elim (Bool.noConfusion hy)

theorem allowed_coherent (f : E → Bool) (h : allowed S f) :
    coherent S f := by
  intro x y hxy
  have a := hxy f h.1
  have b := hxy (fun t => !(f t)) h.2
  cases hx : f x <;> cases hy : f y
  · rfl
  · rw [hx, hy] at a
    exact a rfl
  · change (!(f y)) = true → (!(f x)) = true at b
    rw [hx, hy] at b
    exact False.elim (Bool.noConfusion (b rfl))
  · rfl

theorem mask_classification (full : completeSupport S) (f : E → Bool) :
    allowed S f ↔ coherent S f := by
  constructor
  · exact allowed_coherent S f
  · intro h
    constructor
    · apply full
      intro x y hxy
      rw [h x y hxy]
      exact id
    · apply full
      intro x y hxy
      rw [h x y hxy]
      exact id

/-- Within a component choose original or reversed orientation.
Distinct components cannot acquire new comparabilities. -/
theorem component_reversal (ends : boundaries S) (f : E → Bool)
    (h : allowed S f) (x y : E) :
    decoded S f x y ↔ (if f x then before S y x else before S x y) := by
  have hc := allowed_coherent S f h
  cases hx : f x <;> cases hy : f y
  · change decoded S f x y ↔ before S x y
    constructor
    · intro hd r hr
      have hh := hd r hr
      rw [hx, hy, Bool.xor_false, Bool.xor_false] at hh
      exact hh
    · intro hb r hr
      rw [hx, hy, Bool.xor_false, Bool.xor_false]
      exact hb r hr
  · change decoded S f x y ↔ before S x y
    constructor
    · intro hd
      have hh := hd (fun _ => false) ends.1
      rw [hx, hy] at hh
      exact False.elim (Bool.noConfusion (hh rfl))
    · intro hb
      have hh := hc x y hb
      rw [hx, hy] at hh
      exact False.elim (Bool.noConfusion hh)
  · change decoded S f x y ↔ before S y x
    constructor
    · intro hd
      have hh := hd (fun _ => true) ends.2
      rw [hx, hy] at hh
      exact False.elim (Bool.noConfusion (hh rfl))
    · intro hb
      have hh := hc y x hb
      rw [hx, hy] at hh
      exact False.elim (Bool.noConfusion hh)
  · change decoded S f x y ↔ before S y x
    refine Iff.trans ?_ (all_flips_reverse S x y)
    constructor
    · intro hd r hr
      have hh := hd r hr
      rw [hx, hy] at hh
      exact hh
    · intro hd r hr
      rw [hx, hy]
      exact hd r hr

inductive connected : E → E → Prop
  | refl (x) : connected x x
  | edge {x y} : before S x y → connected x y
  | symm {x y} : connected x y → connected y x
  | trans {x y z} : connected x y → connected y z → connected x z

theorem agree_on_component (f : E → Bool) (h : allowed S f)
    {x y : E} (path : connected S x y) : f x = f y := by
  induction path with
  | refl _ => rfl
  | edge step => exact allowed_coherent S f h _ _ step
  | symm _ ih => exact ih.symm
  | trans _ _ lh rh => exact lh.trans rh

/-- One polarity calibration per connected component fixes the relation. -/
theorem anchored (ends : boundaries S) (f : E → Bool) (h : allowed S f)
    (pins : ∀ x, ∃ a, connected S x a ∧ f a = false) :
    ∀ x y, decoded S f x y ↔ before S x y := by
  intro x y
  obtain ⟨a, path, ha⟩ := pins x
  have hx := (agree_on_component S f h path).trans ha
  refine Iff.trans (component_reversal S ends f h x y) ?_
  rw [hx]
  exact Iff.rfl

theorem connected_dichotomy (ends : boundaries S) (root : E)
    (paths : ∀ x, connected S root x) (f : E → Bool) (h : allowed S f) :
    ((∀ x, f x = false) ∧ (∀ x y, decoded S f x y ↔ before S x y)) ∨
    ((∀ x, f x = true) ∧ (∀ x y, decoded S f x y ↔ before S y x)) := by
  have uniform := fun x => (agree_on_component S f h (paths x)).symm
  cases hz : f root
  · left
    refine ⟨fun x => (uniform x).trans hz, ?_⟩
    intro x y
    refine Iff.trans (component_reversal S ends f h x y) ?_
    rw [uniform x, hz]
    exact Iff.rfl
  · right
    refine ⟨fun x => (uniform x).trans hz, ?_⟩
    intro x y
    refine Iff.trans (component_reversal S ends f h x y) ?_
    rw [uniform x, hz]
    exact Iff.rfl

end Polarity

section Symmetry

variable {E D : Type}

/-- An order rule is invariant under the stabilizer of the data if it is
equivariant under a simultaneous transformation of input and event labels. -/
theorem at_fixed_data (infer : D → E → E → Prop)
    (g : D → D) (p : E → E)
    (equivar : ∀ z x y, infer z x y → infer (g z) (p x) (p y))
    {d : D} (fixed : g d = d) :
    ∀ x y, infer d x y → infer d (p x) (p y) := by
  intro x y h
  have hh := equivar d x y h
  rw [fixed] at hh
  exact hh

theorem swapped_incomparable (R : E → E → Prop)
    (asym : ∀ x y, R x y → ¬ R y x)
    (p : E → E) (preserves : ∀ x y, R x y → R (p x) (p y))
    {x y : E} (xy : p x = y) (yx : p y = x) :
    ¬ R x y ∧ ¬ R y x := by
  constructor
  · intro h
    have hh := preserves x y h
    rw [xy, yx] at hh
    exact asym x y h hh
  · intro h
    have hh := preserves y x h
    rw [xy, yx] at hh
    exact asym y x h hh

/-- One direction around a finite orbit generates a directed cycle. -/
theorem periodic_orbit_incomparable (R : E → E → Prop)
    (irrefl : ∀ x, ¬ R x x)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (p : E → E) (preserves : ∀ x y, R x y → R (p x) (p y))
    (orbit : Nat → E) (step : ∀ n, orbit (n+1) = p (orbit n))
    (n : Nat) (closes : orbit (n+1) = orbit 0) :
    ¬ R (orbit 0) (orbit 1) ∧ ¬ R (orbit 1) (orbit 0) := by
  constructor
  · intro h
    have edges (i : Nat) : R (orbit i) (orbit (i+1)) := by
      induction i with
      | zero => exact h
      | succ i ih =>
        have hh := preserves _ _ ih
        rw [← step i, ← step (i+1)] at hh
        exact hh
    have path (i : Nat) : R (orbit 0) (orbit (i+1)) := by
      induction i with
      | zero => exact h
      | succ i ih => exact trans _ _ _ ih (edges (i+1))
    have loop := path n
    rw [closes] at loop
    exact irrefl _ loop
  · intro h
    have edges (i : Nat) : R (orbit (i+1)) (orbit i) := by
      induction i with
      | zero => exact h
      | succ i ih =>
        have hh := preserves _ _ ih
        rw [← step (i+1), ← step i] at hh
        exact hh
    have path (i : Nat) : R (orbit (i+1)) (orbit 0) := by
      induction i with
      | zero => exact h
      | succ i ih => exact trans _ _ _ (edges (i+1)) ih
    have loop := path n
    rw [closes] at loop
    exact irrefl _ loop

/-- Every putative marked event can be moved while fixing the input.
No equivariant choice of that event is possible. -/
theorem no_unique_origin (d : D) (admissible : (D → D) → (E → E) → Prop)
    (moves : ∀ x : E, ∃ (g : D → D) (p : E → E),
      admissible g p ∧ g d = d ∧ p x ≠ x)
    (choose : D → E)
    (equivar : ∀ (g : D → D) (p : E → E), admissible g p →
      ∀ z, choose (g z) = p (choose z)) : False := by
  obtain ⟨g,p,adm,hg,hp⟩ := moves (choose d)
  have same := equivar g p adm d
  rw [hg] at same
  exact hp same.symm

end Symmetry

section Discrimination

/- Two finite distributions over an observation alphabet A, given by
integer histograms p and q. At each observation a the rule chooses the
first orientation on f(a) of m equiprobable die faces, the other otherwise.
This covers all rational probabilities and rational randomized rules. -/

variable {A : Type}

def mass (p : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => p a + mass p l

def gap (p q : A → Nat) : A → Nat :=
  fun a => (p a - q a) + (q a - p a)

def votes (p q : A → Nat) (m : Nat) (f : A → Nat) : A → Nat :=
  fun a => p a * f a + q a * (m - f a)

def optimal (p q : A → Nat) (m : Nat) : A → Nat :=
  fun a => if p a ≥ q a then m else 0

-- Direct arithmetic lemmas keep even these counting proofs independent
-- of classical choice, propositional extensionality, and quotient axioms.
private theorem distribute (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem cut {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, Nat.zero_add]
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a h)
    | succ b =>
      rw [Nat.succ_sub_succ, Nat.succ_add, ih (Nat.le_of_succ_le_succ h)]

private theorem truncate {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a h)
    | succ b =>
      rw [Nat.succ_sub_succ, ih (Nat.le_of_succ_le_succ h)]

theorem optimal_rule_valid (p q : A → Nat) (m : Nat) :
    ∀ a, optimal p q m a ≤ m := by
  intro a
  unfold optimal
  split
  · exact Nat.le_refl m
  · exact Nat.zero_le m

theorem optimal_at_bin (p q : A → Nat) (m : Nat) (f : A → Nat)
    (valid : ∀ a, f a ≤ m) (a : A) :
    votes p q m f a ≤ votes p q m (optimal p q m) a := by
  unfold votes optimal
  split
  · rename_i h
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    calc
      _ ≤ p a * f a + p a * (m - f a) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
      _ = p a * m := by rw [← Nat.mul_add, cut (valid a)]
  · rename_i h
    have hp : p a ≤ q a := Nat.le_of_lt (Nat.lt_of_not_le h)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
    calc
      _ ≤ q a * f a + q a * (m - f a) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _
      _ = q a * m := by rw [← Nat.mul_add, cut (valid a)]

theorem optimal_at_all_bins (p q : A → Nat) (m : Nat) (f : A → Nat)
    (valid : ∀ a, f a ≤ m) (l : List A) :
    mass (votes p q m f) l ≤ mass (votes p q m (optimal p q m)) l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (optimal_at_bin p q m f valid a) ih

theorem bin_identity (p q : A → Nat) (m : Nat) (a : A) :
    2 * votes p q m (optimal p q m) a = (p a + q a + gap p q a) * m := by
  unfold votes optimal gap
  split
  · rename_i h
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    rw [truncate h, Nat.add_zero, Nat.add_assoc, cut h, distribute, Nat.two_mul]
  · rename_i h
    simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
    have hp : p a ≤ q a := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [truncate hp, Nat.zero_add, Nat.add_comm (p a) (q a), Nat.add_assoc,
        cut hp, distribute, Nat.two_mul]

/-- Exact optimal equal-prior discrimination. If both histograms have
mass N and m,N are positive, divide by 4Nm to get (1 + TV(p,q))/2
where TV is the total variation of the normalized histograms. -/
theorem optimum_identity (p q : A → Nat) (m : Nat) (l : List A) :
    2 * mass (votes p q m (optimal p q m)) l =
      (mass p l + mass q l + mass (gap p q) l) * m := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    simp only [mass]
    rw [Nat.mul_add, bin_identity p q m a, ih, ← distribute]
    rw [Nat.add_add_add_comm (p a + q a) (gap p q a),
        Nat.add_add_add_comm (p a) (q a)]

theorem finite_risk (p q : A → Nat) (m : Nat) (f : A → Nat)
    (valid : ∀ a, f a ≤ m) (l : List A) :
    2 * mass (votes p q m f) l ≤ (mass p l + mass q l + mass (gap p q) l) * m := by
  rw [← optimum_identity p q m l]
  exact Nat.mul_le_mul_left 2 (optimal_at_all_bins p q m f valid l)

/-- For identical distributions every rule achieves exactly half on
average. The right side counts half the 2 * N * m equally likely trials. -/
theorem identical_laws (p : A → Nat) (m : Nat) (f : A → Nat)
    (valid : ∀ a, f a ≤ m) (l : List A) :
    mass (votes p p m f) l = mass p l * m := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    simp only [mass]
    rw [ih, distribute]
    unfold votes
    rw [← Nat.mul_add, cut (valid a)]

end Discrimination

#print axioms all_flips_reverse
#print axioms allowed_coherent
#print axioms mask_classification
#print axioms component_reversal
#print axioms agree_on_component
#print axioms anchored
#print axioms connected_dichotomy
#print axioms at_fixed_data
#print axioms swapped_incomparable
#print axioms periodic_orbit_incomparable
#print axioms no_unique_origin
#print axioms optimal_rule_valid
#print axioms optimal_at_bin
#print axioms optimal_at_all_bins
#print axioms bin_identity
#print axioms optimum_identity
#print axioms finite_risk
#print axioms identical_laws

end Orientation
