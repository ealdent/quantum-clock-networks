import Init

/-!
Binary obstruction for an arbitrary number of laboratories.

wt x y is the diagonal weight at the input and output bit strings x,y.
At each lab one may read the input bit x and prepare x XOR s. Normalization
of the resulting product channels gives the equal-mask hypothesis tested
here. No knowledge of the orientation of the two physical ports is used
in the parity of a pair. We assume these diagonal tests of the process,
not a Hilbert-space formalization of Choi operators. The carrier R can be
any additive commutative monoid, in particular the nonnegative reals.
-/
namespace ChargeParity

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

def mask : (n : Nat) → Bits n → Bits n → Bits n
  | 0, _, _ => ()
  | n+1, x, s => (x.1 ^^ s.1, mask n x.2 s.2)

def parity : (n : Nat) → Bits n → Bool
  | 0, _ => false
  | n+1, x => x.1 ^^ parity n x.2

theorem parity_mask (n : Nat) (x s : Bits n) :
    (parity n x ^^ parity n (mask n x s)) = parity n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ∀ a b c d : Bool, ((a ^^ c) ^^ ((a ^^ b) ^^ d)) = (b ^^ (c ^^ d)) := by decide
    simp only [parity, mask]
    rw [e, ih]

variable {R : Type} [Add R] [Zero R]

def total : (n : Nat) → (Bits n → R) → R
  | 0, f => f ()
  | n+1, f =>
    total n (fun x => f (false,x)) + total n (fun x => f (true,x))

-- Only the explicit additive identities below are needed.
structure Laws (R : Type) [Add R] [Zero R] : Prop where
  comm : ∀ a b : R, a + b = b + a
  zero : ∀ a : R, 0 + a = a
  medial : ∀ a b c d : R, (a+b)+(c+d) = (a+c)+(b+d)

variable (h : Laws R)
include h

theorem total_zero (n : Nat) : total n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, h.zero]

theorem total_add (n : Nat) (f g : Bits n → R) :
    total n (fun x => f x + g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    exact h.medial _ _ _ _

theorem total_swap (n m : Nat) (f : Bits n → Bits m → R) :
    total n (fun x => total m (f x)) = total m (fun y => total n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total]
    simp only [total, total_add h, ih]

theorem total_mask (n : Nat) (x : Bits n) (f : Bits n → R) :
    total n (fun s => f (mask n x s)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : ∀ b : Bool, total n (fun s => f (b, mask n x.2 s)) =
        total n (fun y => f (b,y)) := fun b => ih x.2 (fun y => f (b,y))
    simp only [total, mask, step]
    cases x.1 with
    | false => rfl
    | true => exact h.comm _ _

theorem total_filter (n : Nat) (k : R) (pick : Bool) :
    total (n+1) (fun s => if parity (n+1) s = pick then k else 0) =
    total n (fun _ => k) := by
  rw [total, ← total_add h]
  congr 1
  funext x
  simp only [parity]
  have b : ∀ u v : Bool, (if (false ^^ u) = v then k else 0) +
      (if (true ^^ u) = v then k else 0) = k := by
    intro u v
    cases u <;> cases v <;> simp [h.zero, show k + 0 = k from (h.comm k 0).trans (h.zero k)]
  exact b _ _

def mass (n : Nat) (wt : Bits n → Bits n → R) (b : Bool) :=
  total n (fun x => total n (fun y =>
    if (parity n x ^^ parity n y) = b then wt x y else 0))

-- Each parity sector has the same mass, namely 2^n times the weight k
-- assigned to each deterministic mask for n+1 laboratories.
theorem parity_mass (n : Nat) (wt : Bits (n+1) → Bits (n+1) → R) (k : R)
    (normalized : ∀ s, total (n+1) (fun x => wt x (mask (n+1) x s)) = k)
    (b : Bool) :
    mass (n+1) wt b = total n (fun _ => k) := by
  let m := n+1
  let f := fun (x y : Bits m) => if (parity m x ^^ parity m y) = b then wt x y else 0
  have perm : (fun x => total m (f x)) =
      (fun x => total m (fun s => f x (mask m x s))) :=
    funext fun x => (total_mask h m x (f x)).symm
  change total m (fun x => total m (f x)) = _
  rw [perm, total_swap h, ← total_filter h n k b]
  congr 1
  funext s
  simp only [f, parity_mask]
  change _ = if parity m s = b then k else 0
  by_cases same : parity m s = b
  · simp only [same, ↓reduceIte]
    exact normalized s
  · simp only [same, ↓reduceIte]
    exact total_zero h m

theorem parity_equal (n : Nat) (wt : Bits (n+1) → Bits (n+1) → R) (k : R)
    (normalized : ∀ s, total (n+1) (fun x => wt x (mask (n+1) x s)) = k) :
    mass (n+1) wt false = mass (n+1) wt true :=
  (parity_mass h n wt k normalized false).trans (parity_mass h n wt k normalized true).symm

-- A single incompatible mask already disproves normalized sharp parity.
theorem sharp_impossible (n : Nat) (wt : Bits (n+1) → Bits (n+1) → R) (k : R)
    (nonzero : k ≠ 0)
    (normalized : ∀ s, total (n+1) (fun x => wt x (mask (n+1) x s)) = k)
    (b : Bool)
    (sharp : ∀ x y, (parity (n+1) x ^^ parity (n+1) y) ≠ b → wt x y = 0) :
    False := by
  have existsBits : ∀ t, ∃ _ : Bits t, True := by
    intro t
    induction t with
    | zero => exact ⟨(),trivial⟩
    | succ _ ih => exact ih.elim fun x _ => ⟨(false,x),trivial⟩
  obtain ⟨tail,_⟩ := existsBits n
  let s : Bits (n+1) := ((!b) ^^ parity n tail,tail)
  have diff : parity (n+1) s ≠ b := by
    simp only [s, parity]
    cases b <;> cases parity n tail <;> decide
  have z : (fun x => wt x (mask (n+1) x s)) = (fun _ => (0 : R)) := by
    funext x
    exact sharp x _ (by rw [parity_mask]; exact diff)
  exact nonzero ((normalized s).symm.trans (by rw [z, total_zero h]))

#print axioms parity_mask
#print axioms parity_mass
#print axioms parity_equal
#print axioms sharp_impossible
end ChargeParity
