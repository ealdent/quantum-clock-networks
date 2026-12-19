import Init

/-!
Clock/data gauge transformation on a Boolean cube.

The first half proves the matrix action intertwining identity on wavefunctions,
with arbitrary scalar entries, arbitrary joint-flip masks and arbitrary diagonal.
The second half proves identities for the integer high-sector count and weighted
ensembles. The conversion from a count to entanglement uses the separate
Schmidt-spectrum argument in the paper.
-/
namespace ClockGauge

variable {ι : Type}

abbrev Bits (ι : Type) := ι → Bool
abbrev State (ι : Type) := Bits ι × Bits ι

def twist (c d : Bits ι) : Bits ι := fun i => c i ^^ d i
def opp (d : Bits ι) : Bits ι := fun i => !(d i)
def gauge (s : State ι) : State ι := (s.1, twist s.1 s.2)
def both (a : Bits ι) (s : State ι) : State ι := (twist a s.1, twist a s.2)
def flag (a : Bits ι) (s : State ι) : State ι := (twist a s.1, s.2)
def spin (a : Bits ι) (s : State ι) : State ι := (s.1, twist a s.2)
def reflect (s : State ι) : State ι := (opp s.1, s.2)
def mirror (s : State ι) : State ι := (opp s.1, opp s.2)

theorem untwist (c d : Bits ι) : twist c (twist c d) = d := by
  funext i
  simp only [twist]
  cases c i <;> cases d i <;> rfl

theorem involution (s : State ι) : gauge (gauge s) = s := by
  simp [gauge, untwist]

theorem joint_move (a : Bits ι) (s : State ι) :
    gauge (both a s) = flag a (gauge s) := by
  unfold gauge flag both
  refine Prod.ext rfl ?_
  funext i
  simp only [twist]
  cases a i <;> cases s.1 i <;> cases s.2 i <;> rfl

theorem spin_move (a : Bits ι) (s : State ι) :
    gauge (spin a s) = spin a (gauge s) := by
  unfold gauge spin
  refine Prod.ext rfl ?_
  funext i
  simp only [twist]
  cases a i <;> cases s.1 i <;> cases s.2 i <;> rfl

theorem reflection (s : State ι) : gauge (reflect s) = mirror (gauge s) := by
  unfold gauge reflect mirror
  refine Prod.ext rfl ?_
  funext i
  simp only [twist, opp]
  cases s.1 i <;> cases s.2 i <;> rfl

def bond (w : Bits ι) (i j : ι) : Bool := w i ^^ w j

theorem bond_symm (w : Bits ι) (i j : ι) :
    bond (opp w) i j = bond w i j := by
  unfold bond opp
  cases w i <;> cases w j <;> rfl

/-- Physical four-spin parity equals Ising bond parity in the transformed basis. -/
theorem bond_transform (s : State ι) (i j : ι) :
    (bond s.1 i j ^^ bond s.2 i j) = bond (gauge s).2 i j := by
  simp only [bond, gauge, twist]
  cases s.1 i <;> cases s.2 i <;> cases s.1 j <;> cases s.2 j <;> rfl

section Operators

variable {R : Type} [Zero R] [Add R] [Mul R]
abbrev Wave (ι R : Type) := State ι → R
abbrev Hops (ι R : Type) := List (Bits ι × (Bits ι → R))

/-- Each mask carries a signed or complex hopping coefficient depending
on the clock alone. No positivity or Hermiticity is used for conjugation. -/
def offdiag (moves : Hops ι R) (step : Bits ι → State ι → State ι)
    (f : Wave ι R) (s : State ι) : R :=
  (moves.map (fun t => t.2 s.1 * f (step t.1 s))).sum

variable (A B : Hops ι R) (V : Wave ι R)

def physical (f : Wave ι R) (s : State ι) : R :=
  V (gauge s) * f s + offdiag A both f s + offdiag B spin f s

def bare (f : Wave ι R) (s : State ι) : R :=
  V s * f s + offdiag A flag f s + offdiag B spin f s

theorem conjugate (f : Wave ι R) (s : State ι) :
    physical A B V (f ∘ gauge) s = bare A B V f (gauge s) := by
  simp only [physical, bare, offdiag, Function.comp_apply, joint_move, spin_move]
  rfl

theorem transfer_eigenvector (f : Wave ι R) (e : R)
    (h : ∀ s, bare A B V f s = e * f s) :
    ∀ s, physical A B V (f ∘ gauge) s = e * (f ∘ gauge) s := by
  intro s
  rw [conjugate, h]
  rfl

def evenHops (moves : Hops ι R) : Prop :=
  ∀ t, t ∈ moves → ∀ c, t.2 (opp c) = t.2 c

theorem offdiag_reflect (moves : Hops ι R) (h : evenHops moves)
    (step : Bits ι → State ι → State ι) (comm : ∀ a s, reflect (step a s) = step a (reflect s))
    (f : Wave ι R) (s : State ι) :
    offdiag moves step (f ∘ reflect) s = offdiag moves step f (reflect s) := by
  unfold offdiag
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  change t.2 s.1 * f (reflect (step t.1 s)) = t.2 (opp s.1) * f (step t.1 (reflect s))
  rw [h t ht, comm]

/-- Physical Hamiltonian commutes with clock complementation if the
transformed potential is invariant under simultaneous complementation and
each hopping coefficient is clock-even. -/
theorem commutes_reflection (hA : evenHops A) (hB : evenHops B)
    (hV : ∀ s, V (mirror s) = V s) (f : Wave ι R) (s : State ι) :
    physical A B V (f ∘ reflect) s = physical A B V f (reflect s) := by
  have h : ∀ (a : Bits ι) (x : State ι), reflect (both a x) = both a (reflect x) := by
    intro a x
    refine Prod.ext ?_ rfl
    funext i
    simp only [both, reflect, twist, opp]
    cases a i <;> cases x.1 i <;> rfl
  unfold physical
  rw [reflection, hV, offdiag_reflect A hA both h, offdiag_reflect B hB spin (by intros; rfl)]
  rfl


end Operators

/-- If each step flips the same mask on clock and data, only the two
clock readings are needed to transport the data along the entire walk. -/
def walk : List (Bits ι) → State ι → State ι
  | [], s => s
  | a :: rest, s => walk rest (both a s)

theorem walk_invariant (path : List (Bits ι)) (s : State ι) :
    (gauge (walk path s)).2 = (gauge s).2 := by
  induction path generalizing s with
  | nil => rfl
  | cons a rest ih => rw [walk, ih, joint_move]; rfl

theorem endpoint (path : List (Bits ι)) (s : State ι) :
    (walk path s).2 = twist (walk path s).1 (twist s.1 s.2) := by
  change _ = twist _ (gauge s).2
  rw [← walk_invariant path s]
  exact (untwist _ _).symm

theorem path_independent (p q : List (Bits ι)) (s : State ι)
    (h : (walk p s).1 = (walk q s).1) : (walk p s).2 = (walk q s).2 := by
  rw [endpoint p s, endpoint q s, h]

theorem walk_closed (p : List (Bits ι)) (s : State ι)
    (h : (walk p s).1 = s.1) : walk p s = s := by
  exact Prod.ext h (by rw [endpoint, h, untwist])

def high (b : Bool) : Int := if b then 1 else 0
def z (b : Bool) : Int := if b then -1 else 1
def count (sites : List ι) (d : Bits ι) : Int := (sites.map (fun i => high (d i))).sum
def mag (sites : List ι) (w : Bits ι) : Int := (sites.map (fun i => z (w i))).sum
def bottom (ι : Type) : Bits ι := fun _ => false
def top (ι : Type) : Bits ι := fun _ => true

theorem mag_neg (sites : List ι) (w : Bits ι) :
    mag sites (opp w) = -mag sites w := by
  induction sites with
  | nil => simp [mag]
  | cons i xs ih =>
    have h : z (opp w i) = -z (w i) := by unfold opp; cases w i <;> rfl
    simp only [mag, List.map_cons, List.sum_cons] at *
    omega

theorem reflected_mag (sites : List ι) (s : State ι) :
    mag sites (gauge (reflect s)).2 = -mag sites (gauge s).2 := by
  rw [reflection]
  exact mag_neg _ _

theorem difference (sites : List ι) (c w : Bits ι) :
    count sites (twist (opp c) w) - count sites (twist c w) =
      mag sites (twist c w) := by
  induction sites with
  | nil => simp [count, mag]
  | cons i xs ih =>
    have h : high (twist (opp c) w i) - high (twist c w i) =
        z (twist c w i) := by
      unfold twist opp
      cases c i <;> cases w i <;> rfl
    simp only [count, mag, List.map_cons, List.sum_cons] at *
    omega

theorem gain (sites : List ι) (w : Bits ι) :
    count sites (twist (top ι) w) - count sites (twist (bottom ι) w) = mag sites w := by
  have h : twist (bottom ι) w = w := by
    funext i
    simp [twist, bottom]
  have d := difference sites (bottom ι) w
  rw [h] at d
  rw [h]
  exact d

section Steps
variable [DecidableEq ι]

def flip (i : ι) (c : Bits ι) : Bits ι := fun j => if j = i then !(c j) else c j

theorem untouched (i : ι) (xs : List ι) (c w : Bits ι) (absent : i ∉ xs) :
    count xs (twist (flip i c) w) = count xs (twist c w) := by
  unfold count
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have h : j ≠ i := by intro e; exact absent (e ▸ hj)
  simp [twist, flip, h]

theorem increment (i : ι) (xs : List ι) (c w : Bits ι)
    (uniq : xs.Nodup) (inside : i ∈ xs) :
    count xs (twist (flip i c) w) - count xs (twist c w) = z (twist c w i) := by
  induction xs with
  | nil => simp at inside
  | cons j xs ih =>
    obtain ⟨absent, uniq'⟩ := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp inside with h | h
    · subst j
      have e := untouched i xs c w absent
      have delta : high (twist (flip i c) w i) - high (twist c w i) = z (twist c w i) := by
        simp only [twist, flip, if_true]
        cases c i <;> cases w i <;> rfl
      simp only [count, List.map_cons, List.sum_cons] at *
      omega
    · have hj : j ≠ i := by intro e; exact absent (e.symm ▸ h)
      have same : twist (flip i c) w j = twist c w j := by simp [twist, flip, hj]
      specialize ih uniq' h
      simp only [count, List.map_cons, List.sum_cons, same] at *
      omega

end Steps

/-- Unnormalised integer weights cover rational branch ensembles by clearing
denominators. No positivity is needed for these linear identities. -/
abbrev Ensemble (ι : Type) := List (Int × Bits ι)
def avg (p : Ensemble ι) (f : Bits ι → Int) : Int :=
  (p.map (fun t => t.1 * f t.2)).sum
def score (p : Ensemble ι) (xs : List ι) (c : Bits ι) : Int :=
  avg p (fun w => count xs (twist c w))

theorem avg_diff (p : Ensemble ι) (f g h : Bits ι → Int)
    (e : ∀ w, f w - g w = h w) : avg p f - avg p g = avg p h := by
  induction p with
  | nil => simp [avg]
  | cons a p ih =>
    have m := congrArg (fun n => a.1 * n) (e a.2)
    simp only [Int.mul_sub] at m
    simp only [avg, List.map_cons, List.sum_cons] at *
    omega

theorem ensemble_gain (p : Ensemble ι) (xs : List ι) :
    score p xs (top ι) - score p xs (bottom ι) = avg p (mag xs) := by
  exact avg_diff p _ _ _ (gain xs)

section Steps
variable [DecidableEq ι]

theorem fresh_gain (p : Ensemble ι) (xs : List ι) (c : Bits ι) (i : ι)
    (uniq : xs.Nodup) (inside : i ∈ xs) (fresh : c i = false) :
    score p xs (flip i c) - score p xs c = avg p (fun w => z (w i)) := by
  unfold score
  apply avg_diff
  intro w
  rw [increment i xs c w uniq inside]
  simp [twist, fresh]

theorem tilted (p : Ensemble ι) (xs : List ι) (uniq : xs.Nodup)
    (bias : ∀ i, i ∈ xs → 0 < avg p (fun w => z (w i))) :
    ∀ c : Bits ι, ∀ i, i ∈ xs → c i = false → score p xs c < score p xs (flip i c) := by
  intro c i hi hc
  have a := fresh_gain p xs c i uniq hi hc
  specialize bias i hi
  omega

end Steps

/-- The statement refers to the probability law. Permuting the entries of the
weighted list is immaterial. -/
def symmetric (p : Ensemble ι) : Prop :=
  ∀ f : Bits ι → Int, avg p (fun w => f (opp w)) = avg p f

theorem opposite_score (xs : List ι) (c w : Bits ι) :
    (xs.length : Int) - count xs (twist c w) = count xs (twist c (opp w)) := by
  induction xs with
  | nil => simp [count]
  | cons i xs ih =>
    have h : high (twist c w i) + high (twist c (opp w) i) = 1 := by
      unfold twist opp
      cases c i <;> cases w i <;> rfl
    simp only [count, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at *
    omega

theorem unconditioned (p : Ensemble ι) (sym : symmetric p) (xs : List ι) (c : Bits ι) :
    2 * score p xs c = avg p (fun _ => (xs.length : Int)) := by
  let f := fun w => count xs (twist c w)
  have h := avg_diff p (fun _ => (xs.length : Int)) f (fun w => f (opp w))
    (opposite_score xs c)
  rw [sym f] at h
  change 2 * avg p f = _
  omega

def plus (p : Ensemble ι) (xs : List ι) : Ensemble ι :=
  p.filter (fun t => decide (0 < mag xs t.2))

theorem plus_moment (p : Ensemble ι) (xs : List ι) :
    avg (plus p xs) (mag xs) = avg p (fun w => if 0 < mag xs w then mag xs w else 0) := by
  induction p with
  | nil => simp [avg, plus]
  | cons a p ih =>
    by_cases h : 0 < mag xs a.2
    · simp [avg, plus, h] at *
      exact ih
    · simp [avg, plus, h] at *
      exact ih

/-- Twice the *unnormalised* gain on positive magnetization equals the
absolute moment of the whole symmetric law. Ties contribute zero to both.
To divide by the positive branch mass, handle ties separately. -/
theorem absolute_gain (p : Ensemble ι) (sym : symmetric p) (xs : List ι) :
    2 * (score (plus p xs) xs (top ι) - score (plus p xs) xs (bottom ι)) =
      avg p (fun w => ((mag xs w).natAbs : Int)) := by
  rw [ensemble_gain, plus_moment]
  let f := fun w => if 0 < mag xs w then mag xs w else 0
  have h := avg_diff p (fun w => ((mag xs w).natAbs : Int)) f (fun w => f (opp w))
    (by
      intro w
      unfold f
      simp only [mag_neg]
      split <;> split <;> omega)
  rw [sym f] at h
  change 2 * avg p f = _
  omega

#print axioms opposite_score
#print axioms unconditioned
#print axioms plus_moment
#print axioms absolute_gain

#print axioms commutes_reflection
#print axioms involution
#print axioms joint_move
#print axioms spin_move
#print axioms reflection
#print axioms bond_symm
#print axioms bond_transform
#print axioms conjugate
#print axioms transfer_eigenvector
#print axioms walk_invariant
#print axioms endpoint
#print axioms path_independent
#print axioms walk_closed
#print axioms reflected_mag
#print axioms difference
#print axioms gain
#print axioms increment
#print axioms ensemble_gain
#print axioms fresh_gain
#print axioms tilted
end ClockGauge
