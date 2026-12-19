import Std
/-!
Repeated records in a stationary shell. No selected order or energy minimum.
The exact eigenstate assertion is proved on a finite matrix with the sparsity
property implied by k-record locality. The quantitative part takes operator
bounds as hypotheses and proves the reduction to a concentration function.
The smooth majority is multiplied by m to keep all vote counts integral.
-/
open Lean.Grind Std
namespace Rigid
variable {A R : Type}

def total [CommRing R] (L : List A) (f : A → R) : R := (L.map f).sum

section Algebra
variable [CommRing R]
theorem total_step (a : A) (L : List A) (f : A → R) :
    total (a :: L) f = f a + total L f := by simp [total]

theorem total_eq (L : List A) (f g : A → R) (h : ∀ a ∈ L, f a = g a) :
    total L f = total L g := by unfold total; rw [List.map_congr_left h]

def component (L : List A) (H : A → A → R) (v : A → R) (x : A) :=
  total L (fun y => H x y * v y)

def project (m : Nat) (n : A → Nat) (v : A → R) (x : A) :=
  if m < 2*n x then v x else 0

def sparse (k : Nat) (n : A → Nat) (H : A → A → R) : Prop :=
  ∀ x y, H x y ≠ 0 → (n x ≤ n y + k ∧ n y ≤ n x + k)

/-- n counts votes for one letter on each measurement basis vector. -/
theorem exact_entry {k m : Nat} (n : A → Nat) (H : A → A → R)
    (v : A → R) (small : 2*k < m) (localH : sparse k n H)
    (agree : ∀ y, v y ≠ 0 → n y = 0 ∨ n y = m) (x y : A) :
    H x y * project m n v y = if m < 2*n x then H x y * v y else 0 := by
  unfold project
  by_cases h : H x y = 0
  · split <;> split <;> grind
  by_cases p : v y = 0
  · split <;> split <;> grind
  have ok := localH x y h
  have un := agree y p
  have iff : m < 2*n y ↔ m < 2*n x := by omega
  simp only [iff]
  split <;> grind

theorem total_if (L : List A) (p : Prop) [Decidable p] (f : A → R) :
    total L (fun y => if p then f y else 0) = if p then total L f else 0 := by
  by_cases h : p
  · simp [h]
  · induction L with
    | nil => simp [total,h]
    | cons a L ih =>
      simp only [total_step,h,if_false] at *
      grind

theorem same_shell {k m : Nat} (L : List A) (n : A → Nat) (H : A → A → R)
    (v : A → R) (E : R) (small : 2*k < m) (localH : sparse k n H)
    (agree : ∀ y, v y ≠ 0 → n y = 0 ∨ n y = m)
    (eigen : ∀ x, component L H v x = E*v x) (x : A) :
    component L H (project m n v) x = E*project m n v x := by
  unfold component
  rw [total_eq L _ (fun y => if m < 2*n x then H x y * v y else 0)
       (fun y _ => exact_entry n H v small localH agree x y)]
  rw [total_if]
  change (if m < 2*n x then component L H v x else 0) = _
  rw [eigen x]; unfold project
  split <;> grind

/-- No operation missing any one record can connect opposite unanimous sectors. -/
theorem no_mix {k m : Nat} (n : A → Nat) (T : A → A → R)
    (left right : A → R) (small : k < m) (localT : sparse k n T)
    (l : ∀ x, left x ≠ 0 → n x = m) (r : ∀ y, right y ≠ 0 → n y = 0)
    (x y : A) : left x * T x y * right y = 0 := by
  by_cases hx : left x = 0
  · grind
  by_cases hy : right y = 0
  · grind
  by_cases hT : T x y = 0
  · grind
  have lh := l x hx
  have rh := r y hy
  have tl := localT x y hT
  omega

/-- A diagonal local pin acting as zero on a chosen sector retains that eigenvector. -/
theorem retained {k m : Nat} (L : List A) (n : A → Nat) (H : A → A → R)
    (v pin : A → R) (E : R) (small : 2*k < m) (localH : sparse k n H)
    (agree : ∀ y, v y ≠ 0 → n y = 0 ∨ n y = m)
    (eigen : ∀ x, component L H v x = E*v x)
    (vanish : ∀ x, n x = m → pin x = 0) (x : A) :
    component L H (project m n v) x + pin x * project m n v x =
      E*project m n v x := by
  rw [same_shell L n H v E small localH agree eigen]
  by_cases hx : v x = 0
  · unfold project; split <;> grind
  rcases agree x hx with hx0|hxm
  · unfold project; rw [if_neg (by omega)]; grind
  · rw [vanish x hxm]; grind

end Algebra

def soft (m n : Nat) := min m (8*n-4*m)

theorem Lipschitz (m x y k : Nat) (h : x ≤ y+k) :
    soft m x ≤ soft m y + 8*k := by unfold soft; omega

theorem plateau {m x y k : Nat} (small : 4*k ≤ m)
    (h : x ≤ y+k) (h' : y ≤ x+k)
    (unequal : soft m x ≠ soft m y) :
    m < 4*y ∧ 8*y < 7*m := by unfold soft at *; omega

theorem good_vote {m x y : Nat} (win : 7*m ≤ 8*x) (other : x+y ≤ m) :
    soft m x = m ∧ soft m y = 0 ∧ 4*y ≤ m := by unfold soft; omega

theorem orthogonal {m x y : Nat} (cap : x+y ≤ m) :
    soft m x = 0 ∨ soft m y = 0 := by unfold soft; omega

theorem at_most_three {m a b c d : Nat} (cap : a+b+c+d ≤ m)
    (ha : m < 4*a) (hb : m < 4*b) (hc : m < 4*c) (hd : m < 4*d) :
    False := by omega

section Additive
variable [CommRing R]

theorem total_append (A B : List X) (f : X → R) :
    total (A++B) f = total A f + total B f := by
  induction A with
  | nil => simp [total]; grind
  | cons a A ih => simp only [List.cons_append, total_step, ih]; grind

theorem total_add (L : List A) (f g : A → R) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp [total]; grind
  | cons a L ih => simp only [total_step,ih]; grind

theorem total_mul (L : List A) (f : A → R) (c : R) :
    total L (fun x => c * f x) = c * total L f := by
  induction L with
  | nil => simp [total]; grind
  | cons a L ih => simp only [total_step,ih]; grind

end Additive

section Quantitative
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem total_mono (L : List A) (f g : A → R) (h : ∀ a ∈ L, f a ≤ g a) :
    total L f ≤ total L g := by
  induction L with
  | nil => simp [total]; grind
  | cons a L ih =>
    have ha := h a (by simp)
    have hb := ih (fun x hx => h x (by simp [hx]))
    simp only [total_step]; grind

/-- Maximizing a linear objective with weights in [0,1] and sum at most
the size of the selected prefix. A threshold c separates prefix and remainder. -/
theorem prefix_max (T U : List A) (p t : A → R) (c : R) (pos : 0 ≤ c)
    (top : ∀ x ∈ T, c ≤ p x ∧ t x ≤ 1)
    (tail : ∀ x ∈ U, p x ≤ c ∧ 0 ≤ t x)
    (rank : total (T++U) t ≤ total T (fun _ => (1 : R))) :
    total (T++U) (fun x => p x*t x) ≤ total T p := by
  have h₁ := total_mono T (fun x => p x*t x + c*1) (fun x => p x + c*t x)
    (fun x hx => by
      obtain ⟨h,h'⟩ := top x hx
      have hp := OrderedRing.mul_nonneg (show 0 ≤ p x-c by grind) (show 0 ≤ 1-t x by grind)
      grind)
  have h₂ := total_mono U (fun x => p x*t x) (fun x => c*t x)
    (fun x hx => OrderedRing.mul_le_mul_of_nonneg_right (tail x hx).1 (tail x hx).2)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left rank pos
  rw [total_add, total_add, total_mul T (fun _ => (1 : R)) c, total_mul T t c] at h₁
  rw [total_mul] at h₂
  rw [total_append] at h₃ ⊢
  grind

theorem per_letter {p w t z e : R} (pt : 0 ≤ t) (ut : t ≤ 1)
    (pz : 0 ≤ z) (good : p ≤ w+z) (leak : w ≤ w*t+e) :
    p ≤ p*t + z + e := by
  have a := OrderedRing.mul_le_mul_of_nonneg_right good (show 0 ≤ 1-t by grind)
  have b := OrderedRing.mul_nonneg pz pt
  grind

theorem band_mass (T U : List A) (p t w z e : A → R) (c u v : R) (pos : 0 ≤ c)
    (top : ∀ x ∈ T, c ≤ p x)
    (tail : ∀ x ∈ U, p x ≤ c)
    (rank : total (T++U) t ≤ total T (fun _ => (1 : R)))
    (unit : total (T++U) p = 1)
    (bad : total (T++U) z ≤ u)
    (lost : total (T++U) e ≤ v)
    (mass : ∀ x ∈ T++U, 0 ≤ t x ∧ t x ≤ 1 ∧ 0 ≤ z x ∧
             p x ≤ w x + z x ∧ w x ≤ w x*t x + e x) :
    1 ≤ total T p + u + v := by
  have pre := prefix_max T U p t c pos
    (fun x hx => ⟨top x hx,(mass x (by simp [hx])).2.1⟩)
    (fun x hx => ⟨tail x hx,(mass x (by simp [hx])).1⟩) rank
  have all := total_mono (T++U) p (fun x => p x*t x+z x+e x) (fun x hx => by
    obtain ⟨a,b,d,f,g⟩ := mass x hx
    exact per_letter a b d f g)
  rw [total_add,total_add] at all
  grind
end Quantitative

#print axioms total_step
#print axioms total_eq
#print axioms exact_entry
#print axioms total_if
#print axioms same_shell
#print axioms no_mix
#print axioms retained
#print axioms Lipschitz
#print axioms plateau
#print axioms good_vote
#print axioms orthogonal
#print axioms at_most_three
#print axioms total_append
#print axioms total_add
#print axioms total_mul
#print axioms total_mono
#print axioms prefix_max
#print axioms per_letter
#print axioms band_mass
end Rigid
