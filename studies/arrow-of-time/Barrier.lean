import Init

/-!
Exact communication height for the complete-graph Ising cut.

Bits are classical **relative** spins, e.g. C xor D. A false bit
contributes +1 to magnetization. A step is constrained only by the number
of relative spins it can change. There is no restriction to monotone walks.

This is a result about paths of configurations. It does not imply a
unitary tunneling rate, a spectral gap, or a barrier for a different
Hamiltonian that merely has the same ground-state amplitudes.
-/
namespace RelativeSpinBarrier

abbrev Config := List Bool

def ones : Config → Nat
  | [] => 0
  | true :: xs => ones xs + 1
  | false :: xs => ones xs

def zeros : Config → Nat
  | [] => 0
  | true :: xs => zeros xs
  | false :: xs => zeros xs + 1

/-- Count each unordered disagreeing pair once, at its earlier index. -/
def cut : Config → Nat
  | [] => 0
  | true :: xs => cut xs + zeros xs
  | false :: xs => cut xs + ones xs

/-- On equal-length words this is ordinary Hamming distance. -/
def dist : Config → Config → Nat
  | [], ys => ys.length
  | _ :: xs, [] => xs.length + 1
  | x :: xs, y :: ys => dist xs ys + (if x = y then 0 else 1)

def mag (x : Config) : Int := (zeros x : Int) - (ones x : Int)

theorem size (x : Config) : ones x + zeros x = x.length := by
  induction x with
  | nil => rfl
  | cons z xs ih => cases z <;> simp only [ones, zeros, List.length_cons] <;> omega

theorem cut_product (x : Config) : cut x = ones x * zeros x := by
  induction x with
  | nil => rfl
  | cons z xs ih =>
    cases z <;> simp [cut, ones, zeros, ih, Nat.add_mul, Nat.mul_add]

theorem lipschitz (x y : Config) : ones y ≤ ones x + dist x y := by
  induction x generalizing y with
  | nil => have := size y; simp only [ones, dist]; omega
  | cons z xs ih =>
    cases y with
    | nil => exact Nat.zero_le _
    | cons w ys =>
      have h := ih ys
      cases z <;> cases w <;> simp [ones, dist] <;> omega

/-- Unordered-pair cut expressed via the squared magnetization, over ℕ. -/
theorem mag_identity (x : Config) :
    x.length * x.length = 4 * cut x + (mag x).natAbs * (mag x).natAbs := by
  rw [cut_product, ← size x]
  unfold mag
  rcases Nat.le_total (zeros x) (ones x) with h|h
  · let t := ((zeros x : Int) - (ones x : Int)).natAbs
    have ht : ones x = zeros x + t := by unfold t; omega
    change (ones x + zeros x) * (ones x + zeros x) = 4 * (ones x * zeros x) + t * t
    rw [ht]
    simp only [Nat.mul_add, Nat.mul_comm]
    omega
  · let t := ((zeros x : Int) - (ones x : Int)).natAbs
    have ht : zeros x = ones x + t := by unfold t; omega
    change (ones x + zeros x) * (ones x + zeros x) = 4 * (ones x * zeros x) + t * t
    rw [ht]
    simp only [Nat.mul_add, Nat.mul_comm]
    omega

/-- n spins, at most r changed spins per move, T moves. -/
structure Walk (f : Nat → Config) (n r T : Nat) : Prop where
  len : ∀ t, t ≤ T → (f t).length = n
  jump : ∀ t, t < T → dist (f t) (f (t+1)) ≤ r

variable {n r T a d : Nat} {f : Nat → Config}

theorem crossing (w : Walk f n r T) (p : 0 < mag (f 0)) (q : mag (f T) ≤ 0) :
    ∃ t, t < T ∧ 0 < mag (f t) ∧ mag (f (t+1)) ≤ 0 := by
  induction T with
  | zero => omega
  | succ t ih =>
    by_cases h : 0 < mag (f t)
    · exact ⟨t, Nat.lt_succ_self _, h, q⟩
    have prev : Walk f n r t :=
      ⟨fun i hi => w.len i (by omega), fun i hi => w.jump i (by omega)⟩
    obtain ⟨i, hi, hp, hq⟩ := ih prev (by omega)
    exact ⟨i, by omega, hp, hq⟩

/-- Every walk switching the sign has a configuration with |M| ≤ r. -/
theorem narrow (w : Walk f n r T) (p : 0 < mag (f 0)) (q : mag (f T) ≤ 0) :
    ∃ t, t ≤ T ∧ (mag (f t)).natAbs ≤ r := by
  obtain ⟨i, hi, hp, hq⟩ := crossing w p q
  have h₁ := size (f i)
  have h₂ := size (f (i+1))
  have h₃ := w.len i (by omega)
  have h₄ := w.len (i+1) hi
  have h₅ := w.jump i hi
  have h₆ := lipschitz (f i) (f (i+1))
  by_cases h : (mag (f i)).natAbs ≤ r
  · exact ⟨i, by omega, h⟩
  · refine ⟨i+1, hi, ?_⟩
    unfold mag at *
    omega

/-- Odd N and single-bit moves force a +1 to −1 crossing on one edge. -/
theorem unit_crossing (w : Walk f (2*a+1) 1 T)
    (p : 0 < mag (f 0)) (q : mag (f T) < 0) :
    ∃ t, t < T ∧ mag (f t) = 1 ∧ mag (f (t+1)) = -1 ∧
      cut (f t) = a*(a+1) ∧ cut (f (t+1)) = a*(a+1) := by
  obtain ⟨i, hi, hp, hq⟩ := crossing w p (by omega)
  have h₁ := size (f i)
  have h₂ := size (f (i+1))
  have h₃ := w.len i (by omega)
  have h₄ := w.len (i+1) hi
  have h₅ := w.jump i hi
  have h₆ := lipschitz (f i) (f (i+1))
  unfold mag at hp hq
  refine ⟨i, hi, ?_, ?_, ?_, ?_⟩
  · unfold mag; omega
  · unfold mag; omega
  · rw [cut_product, show ones (f i) = a by omega, show zeros (f i) = a+1 by omega]
  · rw [cut_product, show ones (f (i+1)) = a+1 by omega,
      show zeros (f (i+1)) = a by omega, Nat.mul_comm]

/-- For N=2a+d, a move budget of d+1 cannot skip the entire
    interval of occupancies [a,a+d]. This uses the parity of M. -/
theorem lower_peak (w : Walk f (2*a+d) r T) (hr : r ≤ d+1)
    (p : 0 < mag (f 0)) (q : mag (f T) ≤ 0) :
    ∃ t, t ≤ T ∧ a*(a+d) ≤ cut (f t) := by
  obtain ⟨i, hi, hm⟩ := narrow w p q
  have h₁ := size (f i)
  have h₂ := w.len i hi
  have h₃ : (mag (f i)).natAbs ≤ d := by unfold mag at *; omega
  have h₄ := Nat.mul_self_le_mul_self h₃
  have h₅ := mag_identity (f i)
  rw [h₂] at h₅
  have eq : (2*a+d)*(2*a+d) = 4*(a*(a+d)) + d*d := by
    rw [show 2*a = a+a by omega]
    simp only [Nat.mul_add, Nat.mul_comm]
    omega
  rw [eq] at h₅
  exact ⟨i, hi, by omega⟩

/-- State after flipping the first k spins. -/
def ramp (n k : Nat) : Config :=
  List.replicate k true ++ List.replicate (n-k) false

theorem ramp_size {k : Nat} (h : k ≤ n) : (ramp n k).length = n := by
  simp [ramp]; omega

theorem ramp_start : ramp n 0 = List.replicate n false := by simp [ramp]
theorem ramp_end : ramp n n = List.replicate n true := by simp [ramp]

theorem ramp_succ (n k : Nat) : ramp (n+1) (k+1) = true :: ramp n k := by
  simp [ramp, List.replicate_succ]

theorem ramp_ones {k : Nat} (h : k ≤ n) : ones (ramp n k) = k := by
  induction k generalizing n with
  | zero =>
    rw [ramp_start]
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, ones]; exact ih
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => rw [ramp_succ, ones, ih (by omega)]

theorem dist_self (x : Config) : dist x x = 0 := by
  induction x with
  | nil => rfl
  | cons _ xs ih => simp [dist, ih]

theorem ramp_zero_dist {l : Nat} (h : l ≤ n) :
    dist (List.replicate n false) (ramp n l) = l := by
  induction l generalizing n with
  | zero => rw [ramp_start, dist_self]
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n => simp [List.replicate_succ, ramp_succ, dist, ih (n := n) (by omega)]

theorem ramp_dist {k l : Nat} (h : k ≤ l) (hl : l ≤ n) :
    dist (ramp n k) (ramp n l) = l-k := by
  induction k generalizing n l with
  | zero => rw [ramp_start, ramp_zero_dist hl, Nat.sub_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases l with
      | zero => omega
      | succ l =>
        simp [ramp_succ, dist, ih (l := l) (n := n) (by omega) (by omega)]

/-- Flip a single spin per step except for one jump over the middle. -/
def index (a d t : Nat) : Nat := if t ≤ a then t else t+d-1

def route (a d t : Nat) : Config := ramp (2*a+d) (index a d t)

theorem upper_peak (hd : 0 < d) (hr : d ≤ r) :
    Walk (route a d) (2*a+d) r (2*a+1) ∧
    route a d 0 = List.replicate (2*a+d) false ∧
    route a d (2*a+1) = List.replicate (2*a+d) true ∧
    ∀ t, t ≤ 2*a+1 → cut (route a d t) ≤ a*(a+d) := by
  have bd : ∀ t, t ≤ 2*a+1 → index a d t ≤ 2*a+d := by
    intro t ht; unfold index; split <;> omega
  refine ⟨⟨fun t ht => ramp_size (bd t ht), ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    unfold route
    have le : index a d t ≤ index a d (t+1) := by
      unfold index; split <;> split <;> omega
    rw [ramp_dist le (bd _ ht)]
    unfold index; split <;> split <;> omega
  · unfold route
    rw [show index a d 0 = 0 by simp [index], ramp_start]
  · unfold route
    rw [show index a d (2*a+1) = 2*a+d by unfold index; split <;> omega, ramp_end]
  · intro t ht
    have h₁ := mag_identity (route a d t)
    have h₂ := size (route a d t)
    have h₃ : (route a d t).length = 2*a+d := ramp_size (bd t ht)
    have h₄ : ones (route a d t) = index a d t := ramp_ones (bd t ht)
    have h₅ : d ≤ (mag (route a d t)).natAbs := by
      unfold mag
      unfold index at h₄
      split at h₄ <;> omega
    have h₆ := Nat.mul_self_le_mul_self h₅
    rw [h₃] at h₁
    have eq : (2*a+d)*(2*a+d) = 4*(a*(a+d)) + d*d := by
      rw [show 2*a = a+a by omega]
      simp only [Nat.mul_add, Nat.mul_comm]
      omega
    rw [eq] at h₁
    omega

/-- Exact criterion for connecting the two uniform spin configurations by
    support-bounded moves under a cut ceiling K. For odd n choose d as the
    largest odd integer ≤ r ≤ n, then a=(n−d)/2. -/
theorem exact_barrier (hd : 0 < d) (lo : d ≤ r) (hi : r ≤ d+1) (K : Nat) :
    (∃ T f, Walk f (2*a+d) r T ∧
      f 0 = List.replicate (2*a+d) false ∧
      f T = List.replicate (2*a+d) true ∧
      ∀ t, t ≤ T → cut (f t) ≤ K) ↔ a*(a+d) ≤ K := by
  constructor
  · rintro ⟨T, f, w, p, q, bd⟩
    have h₀ := size (f 0)
    have hT := size (f T)
    have l₀ := w.len 0 (Nat.zero_le _)
    have lT := w.len T (Nat.le_refl _)
    have o₀ : ones (f 0) = 0 := by
      rw [p, ← ramp_start, ramp_ones (Nat.zero_le _)]
    have oT : ones (f T) = 2*a+d := by
      rw [q, ← ramp_end, ramp_ones (Nat.le_refl _)]
    obtain ⟨i, ht, h⟩ := lower_peak w hi (by unfold mag; omega) (by unfold mag; omega)
    exact Nat.le_trans h (bd i ht)
  · intro h
    obtain ⟨w, p, q, bd⟩ := upper_peak (a := a) hd lo
    exact ⟨_, _, w, p, q, fun i ht => Nat.le_trans (bd i ht) h⟩

#print axioms cut_product
#print axioms lipschitz
#print axioms mag_identity
#print axioms crossing
#print axioms narrow
#print axioms unit_crossing
#print axioms lower_peak
#print axioms ramp_dist
#print axioms upper_peak
#print axioms exact_barrier

/-!
A separate quantum estimate for any matrix of bounded support.

The following argument works in real coordinates. Complex Hermitian
matrices can be written in real coordinates by doubling the index and
assigning the same bits to the two coordinates. The proof takes the
scalar identities of an ordered ring as hypotheses to avoid external
dependencies. Pair lists can in particular enumerate the square of any
finite basis, including extra degrees of freedom at fixed spin word.
-/
namespace Variational

theorem dist_symm (x y : Config) : dist x y = dist y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons z xs ih =>
    cases y with
    | nil => rfl
    | cons w ys =>
      cases z <;> cases w <;> simp [dist, ih ys]

theorem strip {x y : Config} (len : x.length = y.length)
    (h : dist x y ≤ r) (p : 0 < mag x) (q : mag y ≤ 0)
    (noTie : mag y ≠ 0) :
    (mag x).natAbs < 2*r ∧ (mag y).natAbs < 2*r := by
  have := lipschitz x y
  have hx := size x
  have hy := size y
  unfold mag at *
  omega

theorem odd_nonzero {x : Config} (len : x.length = 2*a+1) : mag x ≠ 0 := by
  have := size x
  unfold mag; omega

variable {B A : Type} [Zero A]

/-- Every nonzero entry connects equal-length spin words at Hamming
    distance at most r. Other coordinates of the basis are unrestricted. -/
def Supported (bits : B → Config) (r : Nat) (K : B → B → A) : Prop :=
  ∀ x y, K x y ≠ 0 →
    (bits x).length = (bits y).length ∧ dist (bits x) (bits y) ≤ r

def Pos (bits : B → Config) (x : B) := 0 < mag (bits x)
def Near (bits : B → Config) (r : Nat) (x : B) := (mag (bits x)).natAbs < 2*r

instance (bits : B → Config) (x : B) : Decidable (Pos bits x) := by
  unfold Pos; infer_instance
instance (bits : B → Config) (r : Nat) (x : B) : Decidable (Near bits r x) := by
  unfold Near; infer_instance

variable {bits : B → Config} {K : B → B → A}

theorem off_block (s : Supported bits r K) (nt : ∀ x, mag (bits x) ≠ 0)
    {x y : B} (h : K x y ≠ 0) (p : Pos bits x) (q : ¬ Pos bits y) :
    Near bits r x ∧ Near bits r y := by
  obtain ⟨len, hdist⟩ := s x y h
  exact strip len hdist p (Int.le_of_not_gt q) (nt y)

/-- Q is the boundary strip projector. -/
def mask (bits : B → Config) (r : Nat) (v : B → A) (x : B) : A :=
  if Near bits r x then v x else 0

variable [Neg A]

/-- Matrix entry of [K,P₊]. -/
def commEntry (bits : B → Config) (K : B → B → A) (x y : B) : A :=
  if Pos bits x then (if Pos bits y then 0 else - K x y)
  else (if Pos bits y then K x y else 0)

theorem comm_support (s : Supported bits r K) (nt : ∀ x, mag (bits x) ≠ 0)
    (nz : -(0 : A) = 0) (x y : B) :
    commEntry bits K x y =
      if Near bits r x ∧ Near bits r y then commEntry bits K x y else 0 := by
  split
  · rfl
  · rename_i hout
    by_cases h : K x y = 0
    · simp [commEntry, h, nz]
    by_cases px : Pos bits x
    · by_cases py : Pos bits y
      · simp [commEntry, px, py]
      · exact False.elim (hout (off_block s nt h px py))
    · by_cases py : Pos bits y
      · obtain ⟨len, hd⟩ := s x y h
        rw [dist_symm] at hd
        exact False.elim (hout (strip len.symm hd py (Int.le_of_not_gt px) (nt x)).symm)
      · simp [commEntry, px, py]

/-- Z is sign of magnetization. -/
def flip (bits : B → Config) (v : B → A) (x : B) : A :=
  if Pos bits x then v x else - v x

variable [Add A] [Mul A] [LE A]

structure ScalarLaws (A : Type) [Zero A] [Neg A] [Add A] [Mul A] [LE A] : Prop where
  add_zero : ∀ x : A, x + 0 = x
  add_assoc : ∀ x y z : A, x + y + z = x + (y + z)
  add_comm : ∀ x y : A, x + y = y + x
  mul_zero : ∀ x : A, x * 0 = 0
  zero_mul : ∀ x : A, 0 * x = 0
  neg_mul : ∀ x y : A, (-x) * y = -(x * y)
  mul_neg : ∀ x y : A, x * (-y) = -(x * y)
  neg_neg : ∀ x : A, -(-x) = x
  le_trans : ∀ {x y z : A}, x ≤ y → y ≤ z → x ≤ z
  add_le : ∀ {x y : A} (z : A), x ≤ y → z + x ≤ z + y

def entry (K : B → B → A) (v : B → A) (x y : B) : A :=
  v x * K x y * v y

def form (K : B → B → A) (v : B → A) (pairs : List (B × B)) : A :=
  (pairs.map (fun p => entry K v p.1 p.2)).sum

def sqNorm (v : B → A) (basis : List B) : A :=
  (basis.map (fun x => v x * v x)).sum

variable (law : ScalarLaws A)
include law

theorem entry_identity (s : Supported bits r K) (nt : ∀ x, mag (bits x) ≠ 0)
    (v : B → A) (x y : B) :
    entry K (flip bits v) x y + entry K (mask bits r v) x y =
    entry K v x y + entry K (mask bits r (flip bits v)) x y := by
  by_cases inside : Near bits r x ∧ Near bits r y
  · simp only [entry, mask, if_pos inside.1, if_pos inside.2]
    exact law.add_comm _ _
  have vanish (u : B → A) : entry K (mask bits r u) x y = 0 := by
    by_cases hx : Near bits r x
    · have hy : ¬ Near bits r y := fun p => inside ⟨hx,p⟩
      simp only [entry, mask, if_neg hy, law.mul_zero]
    · simp only [entry, mask, if_neg hx, law.zero_mul]
  rw [vanish, vanish]
  by_cases h : K x y = 0
  · simp only [entry, h, law.mul_zero, law.zero_mul]
  by_cases px : Pos bits x
  · by_cases py : Pos bits y
    · simp only [entry, flip, if_pos px, if_pos py]
    · exact False.elim (inside (off_block s nt h px py))
  · by_cases py : Pos bits y
    · obtain ⟨len, hd⟩ := s x y h
      rw [dist_symm] at hd
      exact False.elim (inside (strip len.symm hd py (Int.le_of_not_gt px) (nt x)).symm)
    · simp only [entry, flip, if_neg px, if_neg py, law.neg_mul, law.mul_neg, law.neg_neg]

theorem exchange (x y z w : A) : (x+y)+(z+w) = (x+z)+(y+w) := by
  rw [law.add_assoc x y, ← law.add_assoc y, law.add_comm y z,
    law.add_assoc z y, ← law.add_assoc x z]

/-- Exact finite identity. No sign assumption on matrix entries. -/
theorem energy_identity (s : Supported bits r K) (nt : ∀ x, mag (bits x) ≠ 0)
    (v : B → A) (pairs : List (B × B)) :
    form K (flip bits v) pairs + form K (mask bits r v) pairs =
    form K v pairs + form K (mask bits r (flip bits v)) pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    simp only [form, List.map_cons, List.sum_cons] at *
    rw [exchange law, entry_identity law s nt, ih, exchange law]

theorem norm_flip (bits : B → Config) (v : B → A) (basis : List B) :
    sqNorm (flip bits v) basis = sqNorm v basis := by
  induction basis with
  | nil => rfl
  | cons x xs ih =>
    simp only [sqNorm, List.map_cons, List.sum_cons] at *
    rw [ih]
    unfold flip
    split <;> simp only [law.neg_mul, law.mul_neg, law.neg_neg]

theorem norm_mask_flip (bits : B → Config) (r : Nat) (v : B → A) (basis : List B) :
    sqNorm (mask bits r (flip bits v)) basis = sqNorm (mask bits r v) basis := by
  induction basis with
  | nil => rfl
  | cons x xs ih =>
    simp only [sqNorm, List.map_cons, List.sum_cons] at *
    rw [ih]
    unfold mask
    split
    · unfold flip
      split <;> simp only [law.neg_mul, law.mul_neg, law.neg_neg]
    · rfl

/-- Variational numerator bound for Z v. For K = H − E₀ and ground
    vector v, the first term on the RHS is zero. The only operator
    hypotheses here are explicit quadratic form bounds, 0 ≤ K ≤ ΛI. -/
theorem energy_bound (s : Supported bits r K) (nt : ∀ x, mag (bits x) ≠ 0)
    (v : B → A) (pairs : List (B × B)) (basis : List B) (Λ : A)
    (pos : ∀ u, 0 ≤ form K u pairs)
    (bound : ∀ u, form K u pairs ≤ Λ * sqNorm u basis) :
    form K (flip bits v) pairs ≤
    form K v pairs + Λ * sqNorm (mask bits r v) basis := by
  have h := law.add_le (form K (flip bits v) pairs) (pos (mask bits r v))
  rw [law.add_zero, energy_identity law s nt] at h
  have m := bound (mask bits r (flip bits v))
  rw [norm_mask_flip law] at m
  exact law.le_trans h (law.add_le _ m)

omit law in
def overlap (v u : B → A) (basis : List B) : A :=
  (basis.map (fun x => v x * u x)).sum

theorem sum_perm {l₁ l₂ : List A} (p : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap x y l =>
    simp only [List.sum_cons]
    rw [← law.add_assoc, law.add_comm y x, law.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The squared coordinates of v are invariant under a permutation
    reversing magnetization. This suffices for orthogonality. -/
theorem orthogonal (nt : ∀ x, mag (bits x) ≠ 0)
    (v : B → A) (basis : List B) (R : B → B)
    (perm : (basis.map R).Perm basis)
    (rev : ∀ x, mag (bits (R x)) = -mag (bits x))
    (inv : ∀ x, v (R x) * v (R x) = v x * v x)
    (add_neg : ∀ a : A, a + (-a) = 0)
    (double_zero : ∀ a : A, a+a = 0 → a = 0) :
    overlap v (flip bits v) basis = 0 := by
  have same : overlap v (flip bits v) (basis.map R) = overlap v (flip bits v) basis :=
    sum_perm law (perm.map (fun x => v x * flip bits v x))
  apply double_zero
  suffices h : overlap v (flip bits v) basis +
      overlap v (flip bits v) (basis.map R) = 0 by rw [same] at h; exact h
  clear perm same
  induction basis with
  | nil => exact law.add_zero _
  | cons x xs ih =>
    simp only [overlap, List.map_cons, List.sum_cons] at *
    rw [exchange law, ih, law.add_zero]
    have hx := nt x
    by_cases p : Pos bits x
    · have np : ¬ Pos bits (R x) := by unfold Pos at *; rw [rev]; omega
      simp only [flip, if_pos p, if_neg np, law.mul_neg, inv, add_neg]
    · have np : Pos bits (R x) := by unfold Pos at *; rw [rev]; omega
      simp only [flip, if_neg p, if_pos np, law.mul_neg, inv]
      rw [law.add_comm, add_neg]

/-- The variational gap estimate. The spectral characterization of the
    gap is a hypothesis. No diagonalization is performed here. A
    degenerate ground space gives zero for the second eigenvalue minus
    the first, with multiplicity counted. -/
theorem gap_bound [OfNat A 1]
    (s : Supported bits r K) (nt : ∀ x, mag (bits x) ≠ 0)
    (v : B → A) (pairs : List (B × B)) (basis : List B) (Λ Δ : A)
    (pos : ∀ u, 0 ≤ form K u pairs)
    (bound : ∀ u, form K u pairs ≤ Λ * sqNorm u basis)
    (unit : sqNorm v basis = 1) (ground : form K v pairs = 0)
    (orth : overlap v (flip bits v) basis = 0)
    (gap : ∀ u, sqNorm u basis = 1 → overlap v u basis = 0 → Δ ≤ form K u pairs) :
    Δ ≤ Λ * sqNorm (mask bits r v) basis := by
  have g := gap (flip bits v) ((norm_flip law bits v basis).trans unit) orth
  have h := energy_bound law s nt v pairs basis Λ pos bound
  rw [ground, law.add_comm, law.add_zero] at h
  exact law.le_trans g h

#print axioms strip
#print axioms odd_nonzero
#print axioms comm_support
#print axioms energy_identity
#print axioms norm_flip
#print axioms norm_mask_flip
#print axioms energy_bound
#print axioms orthogonal
#print axioms gap_bound

end Variational
end RelativeSpinBarrier
