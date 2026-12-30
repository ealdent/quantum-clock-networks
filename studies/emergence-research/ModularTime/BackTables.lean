import ModularTime.BackDetector

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

def Regular (f : Table) (m : ℕ) := ∀ p : Path, p.length ≤ m →
  AnalyticLine (fun t => f (atTime p t))

def Varies (f : Table) (m : ℕ) := ∀ p : Path, p.length ≤ m →
  Continuous (fun t => f (atTime p t))

def Fixed (f : Table) := ∀ (w : Word) (s : ℝ), f (moved w s) = f w
def Flip (f : Table) := ∀ w : Word, f w.reverse = conj (f w)
def Agree (f g : Table) (m : ℕ) := ∀ w : Word, w.length ≤ m → f w = g w
def RealThrough (f : Table) (m : ℕ) := ∀ w : Word, w.length ≤ m → (f w).im = 0

def AllYes (f g : Table) (m : ℕ) := ∀ w : Word, w.length ≤ m → ‖f w‖^2 = ‖g w‖^2
def FirstNo (f g : Table) (m : ℕ) := ∀ w : Word, w.length ≤ m →
  ‖f w - f w.tail‖^2 = ‖g w - g w.tail‖^2

structure Readings (f g : Table) (m : ℕ) : Prop where
  yes : AllYes f g m
  no : FirstNo f g m

def weighs (f : Table) (b c a : Word) := f a * conj (f b) * f (join b c a)

def WeightedAnalytic (g : Table) (m : ℕ) := ∀ (p q : Path) (c : Word), p.length=q.length →
  p.length+c.length+q.length ≤ m →
  AnalyticLine (fun t => weighs g (atTime p t) c (atTime q t))

def orient (d : Bool) (g : Table) : Table := if d then (fun w => conj (g w)) else g

variable {f g : Table} {m : ℕ}

theorem Regular.varies (a : Regular f m) : Varies f m :=
  fun p h => (a p h).continuous

theorem Regular.paired (a : Regular f m) : WeightedAnalytic f m := by
  intro p q c _ hle
  have h := a (join p (still c) q) (by simpa using hle)
  simp only [at_join,at_still] at h
  exact ((a q (by omega)).mul (conj_line (a p (by omega)))).mul h

theorem WeightedAnalytic.aimed (b : WeightedAnalytic g m) (d : Bool) : WeightedAnalytic (orient d g) m := by
  cases d with
  | false => exact b
  | true =>
    intro p q c hpq le
    simpa [weighs,orient] using conj_line (b p q c hpq le)

theorem Varies.aimed (b : Varies g m) (d : Bool) : Varies (orient d g) m := by
  cases d with
  | false => exact b
  | true => exact fun p hp => Complex.continuous_conj.comp (b p hp)

theorem Flip.aimed (b : Flip g) (d : Bool) : Flip (orient d g) := by
  cases d with
  | false => exact b
  | true => exact fun w => congrArg conj (b w)

theorem Readings.aimed (e : Readings f g m) (d : Bool) : Readings f (orient d g) m := by
  cases d with
  | false => exact e
  | true =>
    constructor
    · intro w hw
      simpa [orient] using e.yes w hw
    · intro w hw
      simpa [orient,← map_sub] using e.no w hw

theorem Agree.aimed (e : Agree f g m) (p : RealThrough f m) (d : Bool) : Agree f (orient d g) m := by
  cases d with
  | false => exact e
  | true =>
    intro w hw
    apply Complex.ext <;> simp [orient,← e w hw,p w hw]

end ModularTime.ReturnTest

