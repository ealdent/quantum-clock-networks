import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A reversible, order-free comparison and its defect tests.
The variables are coordinates of basis vectors. No step counter appears.
The last scalar estimates apply to projection norms in the accompanying note. -/
namespace Observer.Exchange

structure Word where
  q : Bool
  o : Bool
  m : Bool
  s : Bool
  r : Bool
  deriving DecidableEq

def bridge (w : Word) : Word := {w with o := w.o ^^ w.q}
def edge (w : Word) : Word := ⟨w.q, w.m, w.o, w.s ^^ w.o, w.r ^^ w.m⟩
def failing (w : Word) : Word := ⟨w.q, w.m, w.o, w.s, w.r ^^ w.m⟩
def sham (w : Word) : Word := ⟨w.q, w.m, w.o, w.s, w.r ^^ w.m ^^ w.o⟩
def reversePorts (w : Word) : Word := {w with s := w.r, r := w.s}
def mark (w : Word) : Bool := w.s ^^ w.r
def defect (w : Word) : Bool := w.m ^^ mark w
def exchange (w : Word) : Word := {w with m := w.o, o := w.m}
def leftPort (w : Word) : Word := {w with r := w.r ^^ w.m}
def rightPort (w : Word) : Word := {w with s := w.s ^^ w.m}

theorem routed (w : Word) :
    edge w = rightPort (exchange (leftPort w)) ∧
    sham w = leftPort (exchange (leftPort w)) ∧
    failing w = exchange (leftPort w) := by
  exact ⟨rfl, rfl, rfl⟩

theorem closure (w : Word) :
    bridge (bridge w) = w ∧ edge (edge (edge (edge w))) = w ∧
    sham (sham w) = w ∧ failing (failing (failing (failing w))) = w := by
  cases w
  decide +revert

theorem mirror (w : Word) :
    reversePorts (edge (reversePorts w)) = edge (edge (edge w)) ∧
    reversePorts (bridge w) = bridge (reversePorts w) := by
  cases w
  decide +revert

theorem correct_mark (w : Word) :
    defect (edge w) = defect w ∧ defect (bridge w) = defect w ∧
    defect (sham w) = defect w ∧ defect (failing w) = (defect w ^^ w.o) := by
  cases w
  decide +revert

theorem same_record (w : Word) :
    (edge w).m = w.o ∧ (edge (edge w)).m = w.m ∧
    (edge (edge (edge w))).m = w.o ∧
    (edge w).m = (failing w).m ∧ (edge w).m = (sham w).m := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem material_contrasts (w : Word) :
    ((edge w).m ^^ (edge (bridge w)).m) = w.q ∧
    (mark (edge w) ^^ mark (edge (bridge w))) = w.q ∧
    ((edge w).s ^^ (edge (bridge w)).s) = w.q ∧
    ((edge w).r ^^ (edge (bridge w)).r) = false ∧
    ((edge (edge (edge w))).r ^^ (edge (edge (edge (bridge w)))).r) = w.q := by
  cases w
  decide +revert

theorem wrong_target (w : Word) :
    mark (sham w) = mark (edge w) ∧ (sham w).s = w.s ∧
    ((sham w).s ^^ (sham (bridge w)).s) = false ∧
    ((sham w).r ^^ (sham (bridge w)).r) = w.q := by
  cases w
  decide +revert

theorem indistinguishable_payload (w : Word) :
    defect (leftPort w) = defect (rightPort w) ∧
    defect {w with s := !w.s} = defect {w with r := !w.r} ∧
    defect (reversePorts w) = defect w := by
  cases w
  decide +revert

theorem one_band_wrong (q o o' : Bool) :
    (o' = o ↔ (o' ^^ (!q)) ≠ (o ^^ q)) := by
  decide +revert

/-! Matrix entries of 2 SWAP = I + XX + ZZ − (XZ)(XZ).
delta a b is a Kronecker delta. -/
def delta (a b : Bool) : ℤ := if a = b then 1 else 0
def phase (a : Bool) : ℤ := if a then -1 else 1

theorem swap_expansion (o m u v : Bool) :
    2 * delta u m * delta v o =
    delta u o * delta v m + delta u (!o) * delta v (!m) +
    phase o * phase m * delta u o * delta v m -
    phase o * phase m * delta u (!o) * delta v (!m) := by
  decide +revert

/-! A target vector has norms a,b on the compatible halves of the two
odd bands after division by the common section weight. -/
theorem sharp_bound (a b d z : ℝ) (hd : 0 ≤ d) (hd2 : d^2 = 2)
    (hab : a^2 + b^2 = 1) (hz : 0 ≤ z)
    (hp : 90*z ≤ 46 + 22*(a+b)) :
    (90*z)^2 ≤ (46 + 22*d)^2 := by
  have hs : (a+b)^2 ≤ d^2 := by nlinarith [sq_nonneg (a-b)]
  have ht : a+b ≤ d := by
    by_contra! h
    nlinarith
  have hz' : 90*z ≤ 46 + 22*d := by linarith
  nlinarith

theorem sharp_attainer (d : ℝ) (hd : d^2 = 2) :
    (d/2)^2 + (d/2)^2 = 1 ∧
    (90*((46 + 22*d)/90))^2 = (46 + 22*(d/2 + d/2))^2 := by
  constructor
  · nlinarith
  · ring

theorem bare_memory_leakage :
    1 - (((44 : ℝ) - 46)/90)^2 = 2024/2025 := by ring

/-! Complex amplitudes. Every row in the following local constraints
acts on only one qubit of the five, in addition to the dial. -/
noncomputable section

abbrev Amp := Word → ℂ
def bitO (a : Amp) : Amp := fun w => a {w with o := !w.o}
def bitM (a : Amp) : Amp := fun w => a {w with m := !w.m}
def bitR (a : Amp) : Amp := fun w => a {w with r := !w.r}
def bitS (a : Amp) : Amp := fun w => a {w with s := !w.s}
def signO (a : Amp) : Amp := fun w => if w.o then -a w else a w
def signM (a : Amp) : Amp := fun w => if w.m then -a w else a w
def selM (a h : Amp) : Amp := fun w => if w.m then h w else a w
def selQ (a h : Amp) : Amp := fun w => if w.q then h w else a w

structure Side where
  h : Amp
  a : Amp
  x : Amp
  z : Amp
  xz : Amp

def ready (port : Amp → Amp) (t : Amp) (s : Side) : Prop :=
  s.h = port t ∧ s.a = selM t s.h ∧ s.x = bitO s.a ∧
  s.z = signO s.a ∧ s.xz = bitO (signO s.a)

def side (port : Amp → Amp) (t : Amp) : Side :=
  let a := selM t (port t)
  ⟨port t, a, bitO a, signO a, bitO (signO a)⟩

def summed (s : Side) : Amp :=
  fun w => s.a w + bitM s.x w + signM s.z w - bitM (signM s.xz) w

def route (x y : Amp) (l r : Side) : Prop :=
  ready bitR x l ∧ ready bitS y r ∧
  (∀ w, 2 * r.a w = summed l w) ∧ (∀ w, 2 * l.a w = summed r w)

def U (x : Amp) : Amp := fun w => x (edge (edge (edge w)))
def F (x : Amp) : Amp := fun w => x (bridge w)

theorem side_unique (port : Amp → Amp) (x : Amp) (s : Side) :
    ready port x s ↔ s = side port x := by
  constructor
  · rcases s with ⟨h,a,p,z,xz⟩
    simp only [ready]
    rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    rfl
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem side_sum (port : Amp → Amp) (x : Amp) (w : Word) :
    summed (side port x) w = 2 * (side port x).a (exchange w) := by
  rcases w with ⟨q,(_|_),(_|_),s,r⟩ <;>
    simp [summed, side, exchange, bitO, bitM, signO, signM] <;> ring

theorem route_iff (x y : Amp) (l r : Side) :
    route x y l r ↔ l = side bitR x ∧ r = side bitS y ∧ y = U x := by
  simp only [route, side_unique]
  constructor
  · rintro ⟨rfl, rfl, hc, _⟩
    refine ⟨rfl,rfl,?_⟩
    funext w
    specialize hc (rightPort w)
    rw [side_sum, mul_right_inj' (by norm_num : (2 : ℂ) ≠ 0)] at hc
    rcases w with ⟨q,(_|_),(_|_),(_|_),(_|_)⟩ <;>
      simpa [side, bitS, bitR, selM, exchange, rightPort, U, edge] using hc
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨rfl,rfl,?_,?_⟩ <;> intro w <;> rw [side_sum] <;>
      rcases w with ⟨q,(_|_),(_|_),(_|_),(_|_)⟩ <;>
      simp [side, bitS, bitR, selM, exchange, U, edge]

structure Circle where
  t0 : Amp
  t1 : Amp
  t2 : Amp
  t3 : Amp
  aux0 : Side × Side
  aux1 : Side × Side
  aux2 : Side × Side
  aux3 : Side × Side

def valid (c : Circle) : Prop :=
  route c.t0 c.t1 c.aux0.1 c.aux0.2 ∧
  route c.t1 c.t2 c.aux1.1 c.aux1.2 ∧
  route c.t2 c.t3 c.aux2.1 c.aux2.2 ∧
  route c.t3 c.t0 c.aux3.1 c.aux3.2

def circle (x : Amp) : Circle :=
  let h := fun a b => (side bitR a, side bitS b)
  ⟨x,U x,U (U x),U (U (U x)), h x (U x), h (U x) (U (U x)),
   h (U (U x)) (U (U (U x))), h (U (U (U x))) x⟩

theorem amplitude_closure (x : Amp) :
    U (U (U (U x))) = x ∧ F (F x) = x := by
  have hu (w : Word) := (closure w).2.1
  have hf (w : Word) := (closure w).1
  constructor <;> funext w <;> simp [U,F,hu,hf]

theorem valid_iff (c : Circle) :
    valid c ↔ c = circle c.t0 := by
  rcases c with ⟨a,b,c,d,⟨e,f⟩,⟨g,h⟩,⟨i,j⟩,⟨k,l⟩⟩
  simp only [valid, route_iff]
  constructor
  · rintro ⟨⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,_⟩⟩
    rfl
  · intro h
    cases h
    exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,(amplitude_closure a).1.symm⟩⟩

def zeroRows (c d : Circle) (g h : Amp) : Prop :=
  valid c ∧ valid d ∧ g = bitO c.t0 ∧ h = bitO d.t0 ∧
  d.t0 = selQ c.t0 g ∧ c.t0 = selQ d.t0 h

theorem selector (x : Amp) : selQ x (bitO x) = F x := by
  funext w
  rcases w with ⟨(_|_),(_|_),m,s,r⟩ <;> rfl

theorem kernel (c d : Circle) (g h : Amp) :
    zeroRows c d g h ↔ ∃! x, c = circle x ∧ d = circle (F x) ∧
      g = bitO x ∧ h = bitO (F x) := by
  constructor
  · rintro ⟨hc,hd,rfl,rfl,link,_⟩
    rw [selector] at link
    refine ⟨c.t0, ⟨(valid_iff c).mp hc, ?_, rfl, by rw [link]⟩, ?_⟩
    · exact ((valid_iff d).mp hd).trans (congrArg circle link)
    · rintro y ⟨hy,_⟩
      rw [hy]
      rfl
  · rintro ⟨x,⟨rfl,rfl,rfl,rfl⟩,_⟩
    refine ⟨(valid_iff _).mpr rfl, (valid_iff _).mpr rfl, rfl, rfl,
      (selector x).symm, ?_⟩
    exact (amplitude_closure x).2.symm.trans (selector (F x)).symm

end

#print axioms side_unique
#print axioms side_sum
#print axioms route_iff
#print axioms amplitude_closure
#print axioms valid_iff
#print axioms selector
#print axioms kernel

#print axioms routed
#print axioms closure
#print axioms mirror
#print axioms correct_mark
#print axioms same_record
#print axioms material_contrasts
#print axioms wrong_target
#print axioms indistinguishable_payload
#print axioms one_band_wrong
#print axioms swap_expansion
#print axioms sharp_bound
#print axioms sharp_attainer
#print axioms bare_memory_leakage

end Observer.Exchange
