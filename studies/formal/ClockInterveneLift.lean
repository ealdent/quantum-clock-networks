import Formal.ClockInterveneCertificate

/-! Lift the certificate from four coordinates to the full nine-site
Hamiltonian. A passive Bob bit may be flipped as part of the test. -/
namespace ClockNetwork.Intervene.Relay
open StillGround StillModel StillModel.Site Finset

def source (d : Bool) := if d then X₂ else X₁
def core (d : Bool) (x : Bits) : Core := (x D ^^ d, x A₁, x A₂, x W)

def idle (d e : Bool) (x y : Bits) :=
  ((x B ^^ e) == y B) && (x (source (!d)) == y (source (!d))) &&
    (x Q == y Q) && (x K == y K)

def cell (a b : Bool) (p q : Core) : ℤ :=
  (if a then -1 else 1) * (if a = b then u p q else v p q)

def detected (a b : Bool) (p q : Core) : ℤ :=
  if a = b then (if a then -1 else 1) * matchBoth p q else 0

theorem reduced (a b : Bool) (p q : Core) :
    diff (cell a b) p q + (cell a (!b) p q - cell (!a) b p q) =
    57528 * detected a b p q := by
  obtain ⟨t,s⟩ := certificate p q
  unfold diff at *
  cases a <;> cases b <;> simp only [cell, detected, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, Bool.true_eq_false, if_true, if_false] <;> linarith

def jump (i : Site) (x : Bits) := if enabled i x then StillGround.flip i x else x
def witness (d e : Bool) (x y : Bits) : ℤ :=
  if idle d e x y then cell (x (source d)) (y (source d)) (core d x) (core d y) else 0

def contribution (f : Bits → Bits → ℤ) (x y : Bits) (i : Site) :=
  f x (jump i y) - f (jump i x) y

def difference (f : Bits → Bits → ℤ) (x y : Bits) := ∑ i, contribution f x y i

theorem split_terms (g : Site → ℤ) (d : Bool) :
    (∑ i, g i) = (g D + g A₁ + g A₂ + g W + g (source d)) +
      g B + g (source (!d)) + g Q + g K := by
  have all : (univ : Finset Site) = {D,B,X₁,X₂,A₁,A₂,Q,K,W} := by decide
  rw [all]
  cases d <;> simp [source] <;> ring

theorem gate_rule (d : Bool) (x : Bits) : core d (jump D x) = gate (core d x) := by
  cases d <;> simp [core, gate, jump, enabled] <;> split <;> simp_all [StillGround.flip]

private theorem swap_eq (a b : Bool) : ((!a) == b) = (a == (!b)) := by
  cases a <;> cases b <;> rfl

theorem passive (d e : Bool) (x y : Bits) :
    let g := contribution (witness d e) x y
    g B = 0 ∧ g (source (!d)) = 0 ∧ g Q = 0 ∧ g K = 0 := by
  cases d <;> simp [contribution, witness, idle, core, source, jump, enabled,
    StillGround.flip, swap_eq]

theorem active (d e : Bool) (x y : Bits) :
    let g := contribution (witness d e) x y
    g D + g A₁ + g A₂ + g W + g (source d) =
      if idle d e x y then
        57528 * detected (x (source d)) (y (source d)) (core d x) (core d y)
      else 0 := by
  dsimp only
  unfold contribution witness
  rw [gate_rule, gate_rule, ← reduced]
  have h (i : Site) (k : i = D ∨ i = A₁ ∨ i = A₂ ∨ i = W ∨ i = source d) :
      idle d e x (jump i y) = idle d e x y ∧ idle d e (jump i x) y = idle d e x y := by
    rcases k with rfl|rfl|rfl|rfl|rfl
    · cases d <;> simp [idle, source, jump, enabled] <;> split_ifs <;> constructor <;> rfl
    all_goals cases d <;> constructor <;> rfl
  obtain ⟨a,b⟩ := h D (by simp)
  obtain ⟨c,f⟩ := h A₁ (by simp)
  obtain ⟨j,k⟩ := h A₂ (by simp)
  obtain ⟨l,m⟩ := h W (by simp)
  obtain ⟨n,r⟩ := h (source d) (by simp)
  have t (z : Bits) : jump D z (source d) = z (source d) := by
    cases d <;> simp [jump, source, enabled] <;> split <;> rfl
  rw [a,b,c,f,j,k,l,m,n,r,t,t]
  split
  · cases d <;> rfl
  · norm_num

theorem lifted (d e : Bool) (x y : Bits) :
    difference (witness d e) x y = if idle d e x y then
      57528 * detected (x (source d)) (y (source d)) (core d x) (core d y) else 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := passive d e x y
  rw [difference, split_terms _ d, h₁, h₂, h₃, h₄]
  simpa only [add_zero] using active d e x y

end ClockNetwork.Intervene.Relay
