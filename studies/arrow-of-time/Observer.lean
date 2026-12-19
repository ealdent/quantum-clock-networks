import Std
/-!
An exact majority decoder bound by exponential tilting, with integer weights.

Fix any spin string. Relabel the side of its majority as "aligned". The
first section treats independent uniform site draws with replacement. The
second section treats a uniform ordered sample of distinct sites. A fresh
symmetric readout error has probability v / (u + v) on each draw. Thus if
g sites agree and b disagree, aligned and adverse readout weights are
p = u*g + v*b and m = u*b + v*g. No independence between spins is used.
After 2r draws a tie counts as a decoder error in either orientation.

All proofs use natural numbers. To obtain probabilities divide event
weights by (p + m)^(2r) for repeated draws, or (u + v)^(2r) times the
falling factorial of N for distinct draws. Require a positive denominator.
For ensembles divide also by the total configuration multiplicity. The
readout errors are independent between draws and independent of the sample.
-/
namespace Observer

/-- Sum a payoff over the full binary tree of independent draws. -/
def draws (p m : Nat) : Nat → (Nat → Nat → Nat) → Nat
  | 0, f => f 0 0
  | n+1, f => p * draws p m n (fun g b => f (g+1) b)
            + m * draws p m n (fun g b => f g (b+1))

def errors (p m n : Nat) := draws p m n (fun g b => if g ≤ b then 1 else 0)

theorem total (p m n : Nat) : draws p m n (fun _ _ => 1) = (p + m)^n := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    simp only [draws, ih, Nat.pow_succ]
    grind

theorem scale (p m n d : Nat) (f : Nat → Nat → Nat) :
    draws p m n (fun g b => d * f g b) = d * draws p m n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draws]
    rw [ih (fun g b => f (g+1) b), ih (fun g b => f g (b+1))]
    grind

theorem compare (p m n : Nat) (f h : Nat → Nat → Nat)
    (le : ∀ g b, g+b = n → f g b ≤ h g b) : draws p m n f ≤ draws p m n h := by
  induction n generalizing f h with
  | zero => exact le 0 0 rfl
  | succ n ih =>
    simp only [draws]
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      apply ih
      exact fun g b eq => le _ _ (by omega)
    · apply Nat.mul_le_mul_left
      apply ih
      exact fun g b eq => le _ _ (by omega)

theorem trivialBound (p m n : Nat) : errors p m n ≤ (p+m)^n := by
  rw [←total]
  apply compare
  intros
  split <;> omega

/-- Exact tilted partition function. -/
theorem tilt (p m A B n : Nat) :
    draws p m n (fun g b => B^g * A^b) = (p*B + m*A)^n := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    have h₁ : (fun g b => B^(g+1) * A^b) =
              (fun g b : Nat => B * (B^g * A^b)) := by
      funext g b
      rw [Nat.pow_succ]
      ac_rfl
    have h₂ : (fun g b => B^g * A^(b+1)) =
              (fun g b : Nat => A * (B^g * A^b)) := by
      funext g b
      rw [Nat.pow_succ]
      ac_rfl
    simp only [draws, h₁, h₂]
    rw [scale p m n B (fun g b => B^g * A^b),
        scale p m n A (fun g b => B^g * A^b), ih, Nat.pow_succ]
    grind

theorem tail (p m A B r : Nat) (h : B ≤ A) :
    (A*B)^r * errors p m (2*r) ≤ (p*B + m*A)^(2*r) := by
  unfold errors
  rw [←scale, ←tilt]
  apply compare
  intro g b he
  split
  · rename_i hgb
    have ee : b = r + (r - g) := by omega
    have hh := Nat.pow_le_pow_left h (r - g)
    have ge : g + (r - g) = r := by omega
    rw [Nat.mul_one, Nat.mul_pow, ee, Nat.pow_add]
    calc
      A^r * B^r = B^g * (A^r * B^(r-g)) := by
        conv => lhs; rhs; rw [←ge, Nat.pow_add]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
  · simp

theorem odds (p m A B : Nat) (h : B ≤ A) (bias : m*A ≤ p*B) :
    (p*B + m*A) * (A+B) ≤ 2*A*B*(p+m) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  calc
    (p*B + m*A) * (A+B) = 2*B*(p*B + m*A) + d*(p*B) + d*(m*A) := by
      rw [hd]; grind
    _ ≤ 2*B*(p*B + m*A) + d*(p*B) + d*(p*B) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left d bias) _
    _ = 2*A*B*(p+m) := by rw [hd]; grind

/-- Ties count as errors. A/B is a lower bound on favorable odds. -/
theorem majority (p m A B r : Nat) (h : B ≤ A) (pos : 0 < B)
    (bias : m*A ≤ p*B) :
    errors p m (2*r) * (A+B)^(2*r) ≤ (4*A*B)^r * (p+m)^(2*r) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := r)
    (Nat.mul_pos (Nat.lt_of_lt_of_le pos h) pos))
  calc
    (A*B)^r * (errors p m (2*r) * (A+B)^(2*r)) =
      (A*B)^r * errors p m (2*r) * (A+B)^(2*r) := by ac_rfl
    _ ≤ (p*B + m*A)^(2*r) * (A+B)^(2*r) :=
      Nat.mul_le_mul_right _ (tail p m A B r h)
    _ = ((p*B + m*A) * (A+B))^(2*r) := (Nat.mul_pow _ _ _).symm
    _ ≤ (2*A*B*(p+m))^(2*r) := Nat.pow_le_pow_left (odds p m A B h bias) _
    _ = (A*B)^r * ((4*A*B)^r * (p+m)^(2*r)) := by
      have eq : (2*A*B)^2 = (A*B)*(4*A*B) := by rw [Nat.pow_two]; grind
      rw [Nat.mul_pow, Nat.pow_mul, eq, Nat.mul_pow _ _ r]
      ac_rfl

theorem perfectDraw (p n : Nat) (f : Nat → Nat → Nat) :
    draws p 0 n f = p^n * f n 0 := by
  induction n generalizing f with
  | zero => simp [draws]
  | succ n ih =>
    simp only [draws, Nat.zero_mul, Nat.add_zero, ih, Nat.pow_succ]
    ac_rfl

/-- The exact-odds version also covers zero adverse weight. -/
theorem exactOdds (p m r : Nat) (h : m ≤ p) :
    errors p m (2*r) ≤ (4*p*m)^r := by
  by_cases hz : m = 0
  · subst m
    cases r with
    | zero => simp [errors, draws]
    | succ n =>
      rw [errors, perfectDraw, if_neg (by omega)]
      simp
  have z := majority p m p m r h (by omega) (by exact Nat.le_of_eq (Nat.mul_comm m p))
  rw [Nat.mul_comm _ ((p+m)^(2*r)), Nat.mul_comm ((4*p*m)^r)] at z
  exact Nat.le_of_mul_le_mul_left z (Nat.pow_pos (by omega))

/-- Readout weight in favor of the actual majority. Swap g and b for adverse. -/
def plus (u v g b : Nat) := u*g + v*b

theorem noisyOdds (u v g b a c : Nat)
    (noise : v ≤ u) (spin : b*a ≤ g*c) :
    plus u v b g * plus u v a c ≤ plus u v g b * plus u v c a := by
  unfold plus
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le noise
  have v₁ := Nat.mul_le_mul_left (2*v*d + d*d) spin
  rw [hd]
  calc
    _ = v*v*(b+g)*(a+c) + v*d*(b*c+g*a) + (2*v*d+d*d)*(b*a) := by grind
    _ ≤ v*v*(b+g)*(a+c) + v*d*(b*c+g*a) + (2*v*d+d*d)*(g*c) :=
      Nat.add_le_add_left v₁ _
    _ = _ := by grind

/-- Exact pre-factor identity. After normalization the suppression per
pair of readings is 1 − ((u−v)/(u+v))² ((g−b)/(g+b))². -/
theorem readoutRate (u v g b : Nat) (noise : v ≤ u) (side : b ≤ g) :
    4 * plus u v g b * plus u v b g + ((u-v)*(g-b))^2 = ((u+v)*(g+b))^2 := by
  unfold plus
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le noise
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le side
  rw [hd, he, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  grind

theorem readoutMonotone (u v g b : Nat) (noise : v ≤ u) (side : b ≤ g) :
    plus u v b g ≤ plus u v g b := by
  unfold plus
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le noise
  rw [hd, Nat.add_mul, Nat.add_mul]
  have t := Nat.mul_le_mul_left d side
  omega

theorem noisyTail (u v g b r : Nat) (noise : v ≤ u) (side : b ≤ g) :
    errors (plus u v g b) (plus u v b g) (2*r) ≤
    (((u+v)*(g+b))^2 - ((u-v)*(g-b))^2)^r := by
  have eq := readoutRate u v g b noise side
  rw [←eq, Nat.add_sub_cancel]
  exact exactOdds _ _ _ (readoutMonotone u v g b noise side)

/-- Descriptors of a realized spin configuration, independent of its sign. -/
def up (xs : List Bool) := xs.count true
def down (xs : List Bool) := xs.count false
def agree (xs : List Bool) := max (up xs) (down xs)
def dissent (xs : List Bool) := min (up xs) (down xs)
def margin (xs : List Bool) := agree xs - dissent xs

theorem populations (xs : List Bool) :
    agree xs + dissent xs = xs.length ∧ dissent xs ≤ agree xs := by
  have h : up xs + down xs = xs.length := by
    unfold up down
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp <;> omega
  unfold agree dissent
  omega

theorem flipMargin (xs : List Bool) : margin (xs.map Bool.not) = margin xs := by
  have opp : up (xs.map Bool.not) = down xs ∧ down (xs.map Bool.not) = up xs := by
    unfold up down
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      cases x <;> simp [ih.1, ih.2]
  unfold margin agree dissent
  rw [opp.1, opp.2]
  omega

def failures (u v r : Nat) (xs : List Bool) :=
  errors (plus u v (agree xs) (dissent xs)) (plus u v (dissent xs) (agree xs)) (2*r)

def volume (N u v r : Nat) := ((u+v)*N)^(2*r)
def budget (N u v r D : Nat) := (((u+v)*N)^2 - ((u-v)*D)^2)^r

theorem perString (xs : List Bool) (N u v r D : Nat) (size : xs.length = N)
    (noise : v ≤ u) :
    failures u v r xs ≤
      if D ≤ margin xs then budget N u v r D else volume N u v r := by
  obtain ⟨population, side⟩ := populations xs
  unfold failures
  split
  · rename_i h
    apply Nat.le_trans (noisyTail _ _ _ _ _ noise side)
    unfold budget
    rw [population, size]
    apply Nat.pow_le_pow_left
    have t := Nat.pow_le_pow_left (Nat.mul_le_mul_left (u-v) h) 2
    unfold margin at t
    omega
  · apply Nat.le_trans (trivialBound _ _ _)
    unfold volume
    have eq : plus u v (agree xs) (dissent xs) + plus u v (dissent xs) (agree xs)
                = (u+v)*N := by rw [←size, ←population]; unfold plus; grind
    rw [eq]; exact Nat.le_refl _

abbrev Ensemble := List (Nat × List Bool)

/-- Integer multiplicities allow an arbitrary rational finite law. -/
def mass : Ensemble → (List Bool → Nat) → Nat
  | [], _ => 0
  | (w,xs)::rest, f => w * f xs + mass rest f

def strong (D : Nat) (xs : List Bool) := if D ≤ margin xs then 1 else 0
def weak (D : Nat) (xs : List Bool) := if D ≤ margin xs then 0 else 1

theorem partition (e : Ensemble) (D : Nat) :
    mass e (strong D) + mass e (weak D) = mass e (fun _ => 1) := by
  induction e with
  | nil => rfl
  | cons a e ih =>
    obtain ⟨w, xs⟩ := a
    simp only [mass, strong, weak] at *
    split <;> simp <;> omega

/-- Divide by mass(e) times volume to obtain
Pr(error) ≤ Pr(weak) + Pr(strong) [1 − ((u−v)/(u+v) · D/N)²]^r.
Neither exchangeability nor a product measure on configurations is assumed. -/
theorem ensembleTail (e : Ensemble) (N u v r D : Nat)
    (size : ∀ a ∈ e, a.2.length = N) (noise : v ≤ u) :
    mass e (failures u v r) ≤
      mass e (strong D) * budget N u v r D + mass e (weak D) * volume N u v r := by
  induction e with
  | nil => simp [mass]
  | cons a e ih =>
    obtain ⟨w, xs⟩ := a
    have sub := ih (fun a h => size a (List.mem_cons_of_mem _ h))
    have h := perString xs N u v r D (size (w,xs) (List.mem_cons_self)) noise
    have b := Nat.add_le_add (Nat.mul_le_mul_left w h) sub
    simp only [mass]
    apply Nat.le_trans b
    have eq : (if D ≤ margin xs then budget N u v r D else volume N u v r)
      = strong D xs * budget N u v r D + weak D xs * volume N u v r := by
      unfold strong weak
      split <;> simp
    rw [eq]
    exact Nat.le_of_eq (by grind)

#print axioms Observer.total
#print axioms Observer.tilt
#print axioms Observer.tail
#print axioms Observer.majority
#print axioms Observer.exactOdds
#print axioms Observer.noisyOdds
#print axioms Observer.readoutRate
#print axioms Observer.noisyTail
#print axioms Observer.populations
#print axioms Observer.flipMargin
#print axioms Observer.perString
#print axioms Observer.partition
#print axioms Observer.ensembleTail
end Observer
namespace Observer

/-- Number of ordered samples of n distinct sites. -/
def falling (N : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (N-n) * falling N n

/-- Weighted sum of products over samples of distinct sites. -/
def sym (L H : Nat) : Nat → Nat → Nat → Nat
  | _,_,0 => 1
  | g,b,n+1 => g*L*sym L H (g-1) b n + b*H*sym L H g (b-1) n

/-- Replacing a weight L by the heavier H increases the sum. -/
theorem exchange (L H g b n : Nat) (ord : L ≤ H) :
    sym L H (g+1) b n ≤ sym L H g (b+1) n := by
  induction n generalizing g b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have lg : g*L*sym L H g b n ≤ g*L*sym L H (g-1) (b+1) n := by
      cases g with
      | zero => simp
      | succ g => exact Nat.mul_le_mul_left _ (ih g b)
    have ub : b*H*sym L H (g+1) (b-1) n ≤ b*H*sym L H g b n := by
      cases b with
      | zero => simp
      | succ b => exact Nat.mul_le_mul_left _ (ih g b)
    have mid := Nat.mul_le_mul_right (sym L H g b n) ord
    simp only [sym, Nat.add_sub_cancel]
    calc
      _ = g*L*sym L H g b n + L*sym L H g b n + b*H*sym L H (g+1) (b-1) n := by grind
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add lg mid) ub
      _ = _ := by grind

/-- Forgetting one distinct draw. -/
theorem deletion (L H g b n : Nat) :
    g*sym L H (g-1) b n + b*sym L H g (b-1) n = (g+b-n)*sym L H g b n := by
  induction n generalizing g b with
  | zero => simp [sym]
  | succ n ih =>
    have lg : g*L*( (g-1)*sym L H (g-1-1) b n + b*sym L H (g-1) (b-1) n ) =
        g*L*((g+b-(n+1))*sym L H (g-1) b n) := by
      rw [ih]
      cases g with
      | zero => simp
      | succ g => rw [show g+1-1+b-n = g+1+b-(n+1) by omega]
    have ub : b*H*(g*sym L H (g-1) (b-1) n + (b-1)*sym L H g (b-1-1) n) =
        b*H*((g+b-(n+1))*sym L H g (b-1) n) := by
      rw [ih]
      cases b with
      | zero => simp
      | succ b => rw [show g+(b+1-1)-n = g+(b+1)-(n+1) by omega]
    simp only [sym]
    calc
      _ = g*L*((g-1)*sym L H (g-1-1) b n + b*sym L H (g-1) (b-1) n) +
            b*H*(g*sym L H (g-1) (b-1) n + (b-1)*sym L H g (b-1-1) n) := by grind
      _ = _ := by rw [lg, ub]; grind

theorem association (L H g b n : Nat) (ord : L ≤ H) :
    (g+b)*sym L H g b (n+1) ≤ (g*L+b*H)*((g+b-n)*sym L H g b n) := by
  rw [←deletion, sym]
  cases g with
  | zero => simp; exact Nat.le_of_eq (by ac_rfl)
  | succ g =>
    cases b with
    | zero => simp; exact Nat.le_of_eq (by ac_rfl)
    | succ b =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ord
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (exchange L H g b n ord)
      simp only [Nat.add_sub_cancel]
      rw [ht, hd]
      exact Nat.le.intro (k := (g+1)*(b+1)*d*t) (by grind)

theorem withoutReplacement (L H g b n : Nat) (ord : L ≤ H) :
    (g+b)^n * sym L H g b n ≤ (g*L+b*H)^n * falling (g+b) n := by
  induction n with
  | zero => simp [sym, falling]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, falling]
    calc
      _ = (g+b)^n * ((g+b) * sym L H g b (n+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (association L H g b n ord)
      _ = (g*L+b*H)*(g+b-n)*((g+b)^n * sym L H g b n) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

/-- The full draw tree with a fresh binary symmetric channel for each
distinct sampled site. Each branch removes the sampled site. -/
def distinct (u v : Nat) : Nat → Nat → Nat → (Nat → Nat → Nat) → Nat
  | _,_,0,f => f 0 0
  | g,b,n+1,f =>
    g * (u * distinct u v (g-1) b n (fun i j => f (i+1) j) +
         v * distinct u v (g-1) b n (fun i j => f i (j+1))) +
    b * (v * distinct u v g (b-1) n (fun i j => f (i+1) j) +
         u * distinct u v g (b-1) n (fun i j => f i (j+1)))

def mistakes (u v g b n : Nat) := distinct u v g b n (fun i j => if i ≤ j then 1 else 0)

theorem distinctScale (u v g b n d : Nat) (f : Nat → Nat → Nat) :
    distinct u v g b n (fun i j => d * f i j) = d * distinct u v g b n f := by
  induction n generalizing g b f with
  | zero => rfl
  | succ n ih =>
    simp only [distinct]
    rw [ih (g-1) b (fun i j => f (i+1) j), ih (g-1) b (fun i j => f i (j+1)),
        ih g (b-1) (fun i j => f (i+1) j), ih g (b-1) (fun i j => f i (j+1))]
    grind

theorem distinctCompare (u v g b n : Nat) (f h : Nat → Nat → Nat)
    (le : ∀ i j, i+j = n → f i j ≤ h i j) :
    distinct u v g b n f ≤ distinct u v g b n h := by
  induction n generalizing g b f h with
  | zero => exact le 0 0 rfl
  | succ n ih =>
    simp only [distinct]
    apply Nat.add_le_add <;> apply Nat.mul_le_mul_left <;>
      apply Nat.add_le_add <;> apply Nat.mul_le_mul_left <;>
      apply ih <;> exact fun i j eq => le _ _ (by omega)

theorem distinctTilt (u v g b n A B : Nat) :
    distinct u v g b n (fun i j => B^i * A^j) =
      sym (u*B+v*A) (v*B+u*A) g b n := by
  induction n generalizing g b with
  | zero => simp [distinct, sym]
  | succ n ih =>
    have h₁ : (fun i j => B^(i+1) * A^j) =
              (fun i j : Nat => B * (B^i * A^j)) := by
      funext i j
      rw [Nat.pow_succ]
      ac_rfl
    have h₂ : (fun i j => B^i * A^(j+1)) =
              (fun i j : Nat => A * (B^i * A^j)) := by
      funext i j
      rw [Nat.pow_succ]
      ac_rfl
    simp only [distinct, sym, h₁, h₂]
    rw [distinctScale u v (g-1) b n B (fun i j => B^i * A^j),
        distinctScale u v (g-1) b n A (fun i j => B^i * A^j),
        distinctScale u v g (b-1) n B (fun i j => B^i * A^j),
        distinctScale u v g (b-1) n A (fun i j => B^i * A^j), ih, ih]
    grind

theorem distinctTotal (u v g b n : Nat) :
    distinct u v g b n (fun _ _ => 1) = (u+v)^n * falling (g+b) n := by
  have t := distinctTilt u v g b n 1 1
  simp only [Nat.one_pow, Nat.mul_one, Nat.add_comm v u] at t
  rw [t]
  clear t
  induction n with
  | zero => simp [sym, falling]
  | succ n ih =>
    rw [Nat.pow_succ, falling]
    calc
      _ = (u+v) * ((g+b-n) * sym (u+v) (u+v) g b n) := by
        rw [←deletion, sym]
        grind
      _ = _ := by rw [ih]; ac_rfl

theorem distinctTail (u v g b A B r : Nat) (noise : v ≤ u) (h : B ≤ A) :
    (A*B)^r * ((g+b)^(2*r) * mistakes u v g b (2*r)) ≤
      ((u*g+v*b)*B + (u*b+v*g)*A)^(2*r) * falling (g+b) (2*r) := by
  have tiltBound : (A*B)^r * mistakes u v g b (2*r) ≤
      sym (u*B+v*A) (v*B+u*A) g b (2*r) := by
    unfold mistakes
    rw [←distinctScale, ←distinctTilt]
    apply distinctCompare
    intro i j he
    split
    · rename_i hij
      have ee : j = r + (r - i) := by omega
      have hh := Nat.pow_le_pow_left h (r - i)
      have ge : i + (r - i) = r := by omega
      rw [Nat.mul_one, Nat.mul_pow, ee, Nat.pow_add]
      calc
        A^r * B^r = B^i * (A^r * B^(r-i)) := by
          conv => lhs; rhs; rw [←ge, Nat.pow_add]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    · simp
  have ord : u*B+v*A ≤ v*B+u*A := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le noise
    rw [hd, Nat.add_mul, Nat.add_mul]
    have t := Nat.mul_le_mul_left d h
    omega
  rw [Nat.mul_left_comm, show (u*g+v*b)*B + (u*b+v*g)*A =
      g*(u*B+v*A)+b*(v*B+u*A) by grind]
  exact Nat.le_trans (Nat.mul_le_mul_left _ tiltBound) (withoutReplacement _ _ _ _ _ ord)

theorem integerTail (p m r x d : Nat) (h : m ≤ p)
    (bound : ∀ A B, B ≤ A → (A*B)^r * x ≤ (p*B+m*A)^(2*r) * d) :
    x ≤ (4*p*m)^r * d := by
  by_cases hz : m = 0
  · subst m
    cases r with
    | zero =>
      have t := bound 1 1 (Nat.le_refl _)
      simpa using t
    | succ n =>
      let A := p^(2*(n+1)) * d + 1
      have t := bound A 1 (show 1 ≤ A by unfold A; omega)
      simp only [Nat.mul_one, Nat.zero_mul, Nat.add_zero] at t
      by_cases zx : x = 0
      · rw [zx]; omega
      have lower : A ≤ A^(n+1) := by
        have := Nat.pow_le_pow_right (show A > 0 by unfold A; omega) (Nat.le_add_left 1 n)
        simpa using this
      have bad := Nat.le_trans (Nat.mul_le_mul lower (show 1 ≤ x by omega)) t
      rw [Nat.mul_one] at bad
      unfold A at bad
      omega
  have t := bound p m h
  have eq : (p*m+m*p)^(2*r) = (p*m)^r * (4*p*m)^r := by
    have sq : (p*m+m*p)^2 = (p*m)*(4*p*m) := by grind
    rw [Nat.pow_mul, sq, Nat.mul_pow]
  rw [eq, Nat.mul_assoc] at t
  exact Nat.le_of_mul_le_mul_left t (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))

theorem distinctNoisyTail (u v g b r : Nat) (noise : v ≤ u) (side : b ≤ g) :
    (g+b)^(2*r) * mistakes u v g b (2*r) ≤
      (((u+v)*(g+b))^2 - ((u-v)*(g-b))^2)^r * falling (g+b) (2*r) := by
  rw [←readoutRate u v g b noise side, Nat.add_sub_cancel]
  exact integerTail _ _ _ _ _ (readoutMonotone u v g b noise side)
    (fun _ _ h => distinctTail _ _ _ _ _ _ _ noise h)

def misses (u v r : Nat) (xs : List Bool) :=
  mistakes u v (agree xs) (dissent xs) (2*r)

theorem distinctPerString (xs : List Bool) (N u v r D : Nat) (size : xs.length = N)
    (noise : v ≤ u) :
    N^(2*r) * misses u v r xs ≤
      (if D ≤ margin xs then budget N u v r D else volume N u v r) * falling N (2*r) := by
  obtain ⟨population, side⟩ := populations xs
  rw [size] at population
  unfold misses
  split
  · rename_i h
    have t := distinctNoisyTail _ _ _ _ r noise side
    rw [population] at t
    apply Nat.le_trans t
    apply Nat.mul_le_mul_right
    unfold budget
    apply Nat.pow_le_pow_left
    have t := Nat.pow_le_pow_left (Nat.mul_le_mul_left (u-v) h) 2
    unfold margin at t
    omega
  · unfold volume mistakes
    rw [Nat.mul_comm (u+v), Nat.mul_pow, Nat.mul_assoc, ←population, ←distinctTotal]
    apply Nat.mul_le_mul_left
    apply distinctCompare
    intros
    split <;> omega

/-- Same normalized detector guarantee for uniform sampling without
replacement. For this interpretation require 2r ≤ N, otherwise there
are no samples and both sides of the displayed inequality vanish. -/
theorem distinctEnsembleTail (e : Ensemble) (N u v r D : Nat)
    (size : ∀ a ∈ e, a.2.length = N) (noise : v ≤ u) :
    N^(2*r) * mass e (misses u v r) ≤
      (mass e (strong D) * budget N u v r D + mass e (weak D) * volume N u v r)
        * falling N (2*r) := by
  induction e with
  | nil => simp [mass]
  | cons a e ih =>
    obtain ⟨w, xs⟩ := a
    have sub := ih (fun a h => size a (List.mem_cons_of_mem _ h))
    have h := distinctPerString xs N u v r D (size (w,xs) (List.mem_cons_self)) noise
    have b := Nat.add_le_add (Nat.mul_le_mul_left w h) sub
    simp only [mass]
    rw [Nat.mul_add, Nat.mul_left_comm (N^(2*r)) w]
    apply Nat.le_trans b
    have eq : (if D ≤ margin xs then budget N u v r D else volume N u v r)
      = strong D xs * budget N u v r D + weak D xs * volume N u v r := by
      unfold strong weak
      split <;> simp
    rw [eq]
    exact Nat.le_of_eq (by grind)

#print axioms Observer.exchange
#print axioms Observer.deletion
#print axioms Observer.association
#print axioms Observer.withoutReplacement
#print axioms Observer.distinctTilt
#print axioms Observer.distinctTotal
#print axioms Observer.distinctTail
#print axioms Observer.integerTail
#print axioms Observer.distinctNoisyTail
#print axioms Observer.distinctPerString
#print axioms Observer.distinctEnsembleTail
end Observer
