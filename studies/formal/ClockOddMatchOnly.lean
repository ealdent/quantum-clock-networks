import Formal.ClockOddMatchNormalize

/-!
At fixed positive radius and first odd order, the optimal occupied energy distribution is unique up to reflection. Adding duplicate or empty levels has no effect.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddMatch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First mass)
open OddPeak (cosLevels harmonicSum Quiet)
open Real (cos sin arccos)
open scoped Real ComplexConjugate
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f θ : X → ℝ} {q g φ : Y → ℝ}
variable {k j n m : ℕ} {R : ℝ}

theorem agree (h : OddLag.mass p f = OddLag.mass q g) (n : ℕ) :
    OddLag.moment p f n = OddLag.moment q g n := by
  let s := univ.image f ∪ univ.image g
  have b (i : X) (_ : i ∈ univ) : f i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have c (i : Y) (_ : i ∈ univ) : g i ∈ s := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have d := OddLag.collect p f (fun a => a^n) b
  rw [h,← OddLag.collect q g (fun a => a^n) c] at d
  exact d

theorem reflect (p f : X → ℝ) (k : ℕ) :
    OddLag.moment p (-f) (2*k+1) = - OddLag.moment p f (2*k+1) := by
  simp only [OddLag.moment,Pi.neg_apply,pow_succ _ (2*k),pow_mul,neg_sq,mul_neg,
    sum_neg_distrib]

def Maximizer (p f : X → ℝ) (k : ℕ) (R : ℝ) :=
  OddLag.mass p f = OddLag.mass (OddPeak.law k) (OddPeak.values k R) ∨
  OddLag.mass p (-f) = OddLag.mass (OddPeak.law k) (OddPeak.values k R)

theorem only (y : 0 < R) (w : ∀ i, p i ≠ 0 → |f i| ≤ R) (v : ∀ i, 0 ≤ p i)
    (o : ∑ i, p i = 1) (h : Quiet p f k) :
    |OddLag.moment p f (2*k+1)| = R^(2*k+1)/(2:ℝ)^(2*k) ↔ Maximizer p f k R := by
  constructor
  · intro e
    rcases le_total 0 (OddLag.moment p f (2*k+1)) with r|r
    · rw [abs_of_nonneg r] at e
      exact Or.inl (winner y w v o h e)
    rw [abs_of_nonpos r] at e
    exact Or.inr (winner y (f:=-f) (fun i a => by simpa using w i a) v o
      (fun j l => by rw [reflect,h j l,neg_zero]) (by rw [reflect,e]))
  have a := abs_of_pos (by positivity : 0 < R^(2*k+1)/(2:ℝ)^(2*k))
  rintro (e|e)
  · rw [agree e,OddPeak.exact,a]
  rw [← abs_neg,← reflect,agree e,OddPeak.exact,a]

theorem physical {U : Mat X} {C : UnitaryClock.Model U} {x : X → ℂ} (e : dot x x = 1)
    (h : First (OddLag.weight C x) (OddFlip.levels C x) k)
    (y : 0 < R) (w : ∀ i, OddLag.weight C x i ≠ 0 → |OddFlip.levels C x i| ≤ R) :
    OddPeak.leadingGain C x k = OddPeak.cap k R ↔
      Maximizer (OddLag.weight C x) (OddFlip.levels C x) k R := by
  have o := OddLag.normalized C e
  have a := (OddLag.range h (OddLag.centered C.F o)).1
  have b : 0 < OddScore.shape (2*k+1) 1 1 := sub_pos.mpr (OddPower.strict a zero_lt_one zero_lt_one)
  rw [OddPeak.expand,OddPeak.cap,mul_left_inj' b.ne',div_left_inj' (by positivity : Real.sqrt 3 ≠ 0),
    div_left_inj' (by positivity : ((2*k+1).factorial:ℝ) ≠ 0)]
  exact only y w (OddLag.nonnegative C x) o h.vanish

end ClockNetwork.OddMatch
