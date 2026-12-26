import Formal.ClockOrderLink
import Formal.ClockOrderModel
import Formal.ClockLocalEdit

/-!
Two independent lab settings, with no channel from either lab to the
other lab and Bob jointly. The relay test then fails even if Bob and Charlie
can share arbitrary nonsignalling correlations. In fact the nearest local
imitation of the full table has worst-setting total variation exactly 1/2.
All probabilities are unconditional on outcomes.
-/
noncomputable section
namespace ClockNetwork.StillLimit
open OrderBound OrderLink OrderModel LocalEdit

/-- A common state across x, a complete operation at the lab supplying x,
and one remote effect for each fixed local setting and reported value.
The split into lab and complement can differ for the two directions. -/
theorem quiet_of_local {A B E J : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype J]
    {P : Game} {b : Bool} (ρ : Table (A × E)) (K : Bool → J → B → A → ℂ)
    (complete : ∀ x, Complete (K x)) (F : Bool → Bool → Table E)
    (readout : ∀ x u a, P.g b x u a = event (act (K x) ρ) (F u a)) :
    NoFuture P b := by
  intro u a
  rw [readout, readout, unchanged (complete false), unchanged (complete true)]

/-- Each direction guesses half of its own mass, even for biased Bob. -/
theorem relay_chance {P : Game} (h : Valid P) (quiet : ∀ b, NoFuture P b) :
    guess P = 1/2 := by
  rw [guess, backward h (quiet false), backward h (quiet true)]
  linarith only [bob_total h.ns]

theorem score_limit {P : Game} (h : Valid P) (quiet : ∀ b, NoFuture P b) :
    score P ≤ 3/2 := by
  rw [score, relay_chance h quiet]
  linarith only [chsh_bound h.ns, bob_total h.ns,
    min_le_left (bob P.h false false) (bob P.h false true),
    min_le_right (bob P.h false false) (bob P.h false true)]

/-- Independent fair labs and a Popescu–Rohrlich box. This extremizer
certifies tightness for nonsignalling tables, with no quantum claim. -/
def extreme : Game where
  g := fun _ _ _ _ => 1/4
  h := fun y z b c => if (b ^^ c) = (y && z) then 1/2 else 0

theorem tight_score : Valid extreme ∧ (∀ b, NoFuture extreme b) ∧ score extreme = 3/2 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, fun _ _ _ => rfl, ?_⟩
  · intro y z b c
    change 0 ≤ if (b ^^ c) = (y && z) then (1:ℝ)/2 else 0
    split <;> norm_num
  · intro y z
    cases y <;> cases z <;> norm_num [extreme]
  · intro y b
    cases y <;> cases b <;> norm_num [bob, extreme]
  · intro z c
    cases z <;> cases c <;> norm_num [extreme]
  · intros
    norm_num [extreme]
  · intro b x u
    cases b <;> norm_num [bob, extreme]
  · norm_num [score, chsh, guess, side, extreme]

/-- Already a single joint report probability must miss by 1/4 in
one of two settings. One direction alone suffices. -/
theorem cell_gap (v r s : ℝ) {P : Game} {b : Bool} (quiet : NoFuture P b) (u a : Bool) :
    1/4 ≤ max |P.g b false u a - (game v r s).g b false u a|
              |P.g b true u a - (game v r s).g b true u a| := by
  rw [quiet, g_law, g_law]
  cases a <;> norm_num <;> by_contra! e <;>
    linarith only [(abs_lt.mp e.1).1, (abs_lt.mp e.1).2,
      (abs_lt.mp e.2).1, (abs_lt.mp e.2).2]

/-- An event on the four binary outputs, allowing arbitrary correlations. -/
abbrev Event := Bool → Bool → Bool × Bool → Bool

def mass (p : Law) (i j y z : Bool) (f : Event) : ℝ :=
  p i j y z false false (f false false) + p i j y z false true (f false true) +
  p i j y z true false (f true false) + p i j y z true true (f true true)

/-- On finite probability tables, this is worst-setting total variation ≤ ε. -/
def Within (p q : Law) (ε : ℝ) : Prop :=
  ∀ i j y z f, |mass p i j y z f - mass q i j y z f| ≤ ε

def hit (i j : Bool) : Event :=
  fun b _ a => if b then a.1 == j else a.2 == i

theorem hit_mean (p : Law) :
    guess (fromLaw p) =
    (mass p false false false false (hit false false) + mass p false false false true (hit false false) +
     mass p false true false false (hit false true) + mass p false true false true (hit false true) +
     mass p true false false false (hit true false) + mass p true false false true (hit true false) +
     mass p true true false false (hit true true) + mass p true true false true (hit true true))/8 := by
  unfold hit
  simp only [guess, side, fromLaw, report, mass, Bool.false_eq_true, if_true, if_false]
  ring

/-- Fixed settings in the distance, no coarse-graining in the hypothesis.
Averaging just eight event probabilities suffices for the lower bound. -/
theorem distance_floor (v r s : ℝ) {p : Law} {ε : ℝ}
    (h : Valid (fromLaw p)) (quiet : ∀ b, NoFuture (fromLaw p) b)
    (near : Within p (OrderEcho.probability v r s) ε) : 1/2 ≤ ε := by
  have e := relay_chance h quiet
  have t := guess_eq v r s
  rw [game, hit_mean] at t
  rw [hit_mean] at e
  have gap (i j z : Bool) := (abs_le.mp (near i j false z (hit i j))).1
  linarith only [e,t, gap false false false, gap false false true, gap false true false,
    gap false true true, gap true false false, gap true false true, gap true true false,
    gap true true true]


/-! ## Attainability by a shared random variable

A fair bit m selects two *fixed* dummy inputs (m,m) independently of
the actual settings. The labs return (false,m) or (m,false) according to a
second fair bit d. Bob and Charlie use the shared-coin implementation of
sector d. The low branch uses smaller weights to keep that coin physical.
-/

def trim (r : ℝ) : ℝ := max 0 (2*r - 1)

theorem coin_weights {r t : ℝ} (hr : r ≤ 1) (ht : t ≤ 1) (hs : r+t ≤ 3/2) :
    0 ≤ trim r ∧ 0 ≤ trim t ∧ trim r + trim t ≤ 1 := by
  refine ⟨le_max_left _ _, le_max_left _ _, ?_⟩
  unfold trim
  rcases le_total (2*r-1) 0 with a | a <;> rcases le_total (2*t-1) 0 with b | b <;>
    simp [a, b] <;> linarith

/-- Even at unit visibility, nonnegative fitted axes in the unit disk
satisfy the hypotheses allowing the local coin. -/
theorem disk {r t : ℝ} (h : r^2 + t^2 ≤ 1) :
    r ≤ 1 ∧ t ≤ 1 ∧ r+t ≤ 3/2 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg t]
  · nlinarith [sq_nonneg r]
  · nlinarith [sq_nonneg (r-t), sq_nonneg (r+t-3/2)]

def localLaw (r t : ℝ) : Law := fun _ _ y z b c f =>
  (simulator (trim r) (trim t) false false y z b c f +
   simulator r 0 true true y z b c f)/2

def avg (p : Bool → ℝ) := (p false + p true)/2

def charlie (r t : ℝ) (m d k z c : Bool) : ℝ :=
  if m then response r 0 d k z c else response (trim r) (trim t) d k z c

theorem charlie_valid {r t : ℝ} (hr : 0 ≤ r) (h : r^2 + t^2 ≤ 1) (m d k z : Bool) :
    (∀ c, 0 ≤ charlie r t m d k z c) ∧
      charlie r t m d k z false + charlie r t m d k z true = 1 := by
  obtain ⟨hr',ht',hs⟩ := disk h
  obtain ⟨hu,hv,hw⟩ := coin_weights hr' ht' hs
  cases m
  · exact coin_law hu hv hw d k z
  · exact coin_law hr (le_refl 0) (by linarith) d k z

/-- Three independent shared bits. Both labs use only m,d. Bob uses
only d,k,y and Charlie samples a normalized response using only m,d,k,z.
No party receives either actual lab setting. -/
theorem three_coins (r t : ℝ) (i j y z b c : Bool) (f : Bool × Bool → Bool) :
    localLaw r t i j y z b c f =
    avg fun m => avg fun d =>
      if f (if d then (m,false) else (false,m)) then
        avg fun k => if b = (if y then k else d) then charlie r t m d k z c else 0
      else 0 := by
  simp [localLaw, simulator, shared_coin, avg, charlie]

theorem local_g (r t : ℝ) (b x u a : Bool) :
    (fromLaw (localLaw r t)).g b x u a = 1/4 := by
  cases b <;> cases a <;>
    norm_num [fromLaw, report, localLaw, simulator, sector, OrderEcho.sign] <;> ring

theorem local_quiet (r t : ℝ) (b : Bool) : NoFuture (fromLaw (localLaw r t)) b := by
  intro u a
  rw [local_g, local_g]

theorem local_valid {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht' : t ≤ 1) (hs : r+t ≤ 3/2) :
    Valid (fromLaw (localLaw r t)) := by
  obtain ⟨hu,hv,hw⟩ := coin_weights hr' ht' hs
  have low := ns hu hv hw
  have high := ns hr (show (0 : ℝ) ≤ 0 by norm_num) (by linarith)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y z b c
    simp [fromLaw, localLaw, simulator]
    linarith only [(low false).nonneg y z b c, (low true).nonneg y z b c,
      (high false).nonneg y z b c, (high true).nonneg y z b c]
  · intro y z
    simp [fromLaw, localLaw, simulator]
    linarith only [(low false).total y z, (low true).total y z,
      (high false).total y z, (high true).total y z]
  · intro y b
    simp [fromLaw, bob, localLaw, simulator]
    have a := (low false).left y b
    have c := (low true).left y b
    have d := (high false).left y b
    have e := (high true).left y b
    unfold bob at a c d e
    linarith only [a,c,d,e]
  · intro z c
    simp [fromLaw, localLaw, simulator]
    linarith only [(low false).right z c, (low true).right z c,
      (high false).right z c, (high true).right z c]
  · intro b x u a
    rw [local_g]
    norm_num
  · intro b x u
    rw [local_g, local_g]
    cases b <;> norm_num [bob, fromLaw, localLaw, simulator, sector, OrderEcho.sign] <;> ring

/-- Four BC cells selected by an event, summed by Charlie's output. -/
def row (d : Bool) (r t : ℝ) (y z : Bool) (f : Bool → Bool → Bool) : ℝ :=
  (if f false false then sector d r t y z false false else 0) +
  (if f true false then sector d r t y z true false else 0) +
  (if f false true then sector d r t y z false true else 0) +
  (if f true true then sector d r t y z true true else 0)

theorem row_range {d : Bool} {r t : ℝ} (h : NoSignal (sector d r t))
    (y z : Bool) (f : Bool → Bool → Bool) : 0 ≤ row d r t y z f ∧ row d r t y z f ≤ 1 := by
  have hi (b c : Bool) : (if f b c then sector d r t y z b c else 0) ≤ sector d r t y z b c := by
    split
    · exact le_rfl
    · exact h.nonneg ..
  have lo (b c : Bool) : 0 ≤ (if f b c then sector d r t y z b c else 0) := by
    split
    · exact h.nonneg ..
    · exact le_rfl
  unfold row
  constructor
  · linarith only [lo false false, lo false true, lo true false, lo true true]
  · linarith only [h.total y z, hi false false, hi false true, hi true false, hi true true]

def view (f : Event) (d m : Bool) : Bool → Bool → Bool :=
  fun b c => f b c (if d then (m,false) else (false,m))

theorem decompose (r t : ℝ) (i j y z : Bool) (f : Event) :
    mass (simulator r t) i j y z f =
    let u := if i = false ∧ j = false then t else 0
    (row false r u y z (view f false i) + row true r u y z (view f true j))/2 := by
  simp [mass, simulator, row, view]
  ring

theorem local_mass (r t : ℝ) (i j y z : Bool) (f : Event) :
    mass (localLaw r t) i j y z f =
    (mass (simulator (trim r) (trim t)) false false y z f +
      mass (simulator r 0) true true y z f)/2 := by
  unfold mass localLaw
  ring


/-- At 00, the local zero-label component scaled by its weight 1/2
is dominated cell by cell by the target. -/
theorem cover_zero {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (y z : Bool) (f : Bool → Bool → Bool) :
    row false (trim r) (trim t) y z f + row true (trim r) (trim t) y z f ≤
    2 * (row false r t y z f + row true r t y z f) := by
  have rlo : 2*r-1 ≤ trim r := le_max_right ..
  have tlo : 2*t-1 ≤ trim t := le_max_right ..
  have rhi : trim r ≤ r := max_le hr (by linarith)
  have thi : trim t ≤ t := max_le ht (by linarith)
  have point (b c : Bool) :
      (if f b c then sector false (trim r) (trim t) y z b c else 0) +
      (if f b c then sector true (trim r) (trim t) y z b c else 0) ≤
      2 * ((if f b c then sector false r t y z b c else 0) +
           (if f b c then sector true r t y z b c else 0)) := by
    split
    · cases y <;> cases z <;> cases b <;> cases c <;>
        norm_num [sector, OrderEcho.sign] <;> linarith
    · norm_num
  unfold row
  linarith only [point false false, point false true, point true false, point true true]

/-- A pair of cells with fixed c. One law has total weight one on the pair.
The other assigns p to each cell. -/
theorem pair_cap {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (u v : Bool) :
    (if u then a else 0) + (if v then b else 0) ≤
    (if u then p else 0) + (if v then p else 0) + (1-p) := by
  cases u <;> cases v <;> simp <;> linarith

/-- For mixed inputs and y=1, the target's zero-label sector is uniform
in b at each c. The local zero-label part is uniform in c. -/
theorem cover_mixed_x {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht' : t ≤ 1)
    (hs : r+t ≤ 3/2) (d z : Bool) (f : Bool → Bool → Bool) :
    row false (trim r) (trim t) true z f + row true (trim r) (trim t) true z f ≤
    2 * row d r 0 true z f + 1 := by
  obtain ⟨hu,hv,hw⟩ := coin_weights hr' ht' hs
  have low := ns hu hv hw
  let A := fun b c => sector false (trim r) (trim t) true z b c + sector true (trim r) (trim t) true z b c
  have nonneg (b c : Bool) : 0 ≤ A b c :=
    add_nonneg ((low false).nonneg ..) ((low true).nonneg ..)
  have tot (c : Bool) : A false c + A true c = 1 := by
    cases c <;> cases z <;> simp [A, sector, OrderEcho.sign] <;> ring
  let p := fun c => 2 * sector d r 0 true z false c
  have p_lo (c : Bool) : 0 ≤ p c := by
    cases d <;> cases c <;> norm_num [p, sector, OrderEcho.sign] <;> linarith
  have p_hi (c : Bool) : p c ≤ 1 := by
    cases d <;> cases c <;> norm_num [p, sector, OrderEcho.sign] <;> linarith
  have p_total : p false + p true = 1 := by
    cases d <;> simp [p, sector, OrderEcho.sign] <;> ring
  have unif (c : Bool) : sector d r 0 true z true c = sector d r 0 true z false c := by
    simp [sector]
  have pair (c : Bool) := pair_cap (nonneg false c) (nonneg true c)
    (tot c) (p_lo c) (p_hi c) (f false c) (f true c)
  simp only [A, p, ite_add_zero, ← mul_ite_zero] at pair
  unfold row
  rw [unif false, unif true]
  unfold p at p_total
  linarith only [pair false, pair true, p_total]


/-- For y=0, Bob identifies d. The target for mixed inputs covers at
least half of the component with the right d. The other d has mass one
in these unnormalized units. -/
theorem cover_mixed {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht' : t ≤ 1)
    (hs : r+t ≤ 3/2) (d y z : Bool) (f : Bool → Bool → Bool) :
    row false (trim r) (trim t) y z f + row true (trim r) (trim t) y z f ≤
    2 * row d r 0 y z f + 1 := by
  cases y
  · obtain ⟨hu,hv,hw⟩ := coin_weights hr' ht' hs
    have cap (k : Bool) := (row_range (ns hu hv hw k) false z f).2
    have rlo : 2*r-1 ≤ trim r := le_max_right ..
    have rhi : trim r ≤ r := max_le hr (by linarith)
    have part : row d (trim r) (trim t) false z f ≤ 2 * row d r 0 false z f := by
      cases d <;> norm_num [row, sector, OrderEcho.sign] <;> split_ifs <;> linarith
    cases d
    · linarith only [part, cap true]
    · linarith only [part, cap false]
  · exact cover_mixed_x hr hr' ht' hs d z f

theorem excess {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : r+t ≤ 3/2) (i j y z : Bool) (f : Event) :
    mass (localLaw r t) i j y z f - mass (simulator r t) i j y z f ≤ 1/2 := by
  obtain ⟨hu,hv,hw⟩ := coin_weights hr' ht' hs
  have low (d : Bool) := (row_range (ns hu hv hw d) y z (view f false false)).2
  have high (d : Bool) := row_range (ns hr (show (0:ℝ) ≤ 0 by norm_num) (by linarith) d)
    y z (view f d true)
  have same : view f true false = view f false false := rfl
  rw [local_mass]
  cases i <;> cases j <;>
    simp only [decompose, Bool.true_eq_false, and_self, false_and, and_false, if_false, if_true, same]
  · linarith only [cover_zero hr hr' ht ht' y z (view f false false),
      (high false).2, (high true).2]
  · linarith only [cover_mixed hr hr' ht' hs false y z (view f false false),
      (high false).2, (high true).1]
  · linarith only [cover_mixed hr hr' ht' hs true y z (view f false false),
      (high false).1, (high true).2]
  · linarith only [low false, low true, (high false).1, (high true).1]

/-- Complementation needs only normalization, which holds algebraically
before imposing positivity of the physical parameters. -/
theorem complement_row (d : Bool) (r t : ℝ) (y z : Bool) (f : Bool → Bool → Bool) :
    row d r t y z (fun b c => !(f b c)) + row d r t y z f = 1 := by
  have pair (b c : Bool) :
      (if !(f b c) then sector d r t y z b c else 0) +
      (if f b c then sector d r t y z b c else 0) = sector d r t y z b c := by
    cases f b c <;> simp
  have total : sector d r t y z false false + sector d r t y z true false +
      sector d r t y z false true + sector d r t y z true true = 1 := by
    cases d <;> cases y <;> cases z <;> norm_num [sector, OrderEcho.sign] <;> ring
  unfold row
  linarith only [pair false false, pair false true, pair true false, pair true true, total]

theorem complement_mass (r t : ℝ) (i j y z : Bool) (f : Event) :
    mass (simulator r t) i j y z (fun b c a => !(f b c a)) +
    mass (simulator r t) i j y z f = 1 := by
  rw [decompose, decompose]
  let u := if i = false ∧ j = false then t else 0
  have h (d m : Bool) : row d r u y z (view (fun b c a => !(f b c a)) d m) +
      row d r u y z (view f d m) = 1 := complement_row d r u y z (view f d m)
  dsimp only
  rw [← add_div, add_add_add_comm, h, h]
  norm_num

/-- A matching local model for *every* event and setting, including
the unscored cells. The lower bound held even for nonsignalling models. -/
theorem attained {v r s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ v*s) (h : r^2 + (v*s)^2 ≤ 1) :
    Valid (fromLaw (localLaw r (v*s))) ∧
    (∀ b, NoFuture (fromLaw (localLaw r (v*s))) b) ∧
    Within (localLaw r (v*s)) (OrderEcho.probability v r s) (1/2) := by
  obtain ⟨hr',ht',hs⟩ := disk h
  refine ⟨local_valid hr hr' ht' hs, local_quiet _ _, ?_⟩
  rw [reproduce]
  intro i j y z f
  refine abs_le.mpr ⟨?_, excess hr hr' ht ht' hs i j y z f⟩
  have other := excess hr hr' ht ht' hs i j y z (fun b c a => !(f b c a))
  rw [local_mass] at other ⊢
  linarith only [other, complement_mass r (v*s) i j y z f,
    complement_mass (trim r) (trim (v*s)) false false y z f, complement_mass r 0 true true y z f]

end ClockNetwork.StillLimit
