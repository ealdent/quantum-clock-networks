import ModularTime.LineFixed

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {D : Table X K} {H' S' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  {R : Realization D H} {R' : Realization D H'}

namespace Realization
variable (R : Realization D H)

def begin2 (s t : X × Bool) := (R.actual t).op ((R.actual s).op (R.W D.g))

theorem from2 (s t : X × Bool) (l : List (X × Bool)) :
    R.history (s::t::l) = run R.actual l (R.begin2 s t) := by
  rw [← R.written]; rfl

theorem after {δ : ℝ} (p : 0 ≤ δ)
    (h : 1-δ ∈ lowerBounds (averages (kernel R.h))) (s t : X × Bool) (l : List (X × Bool)) :
    |‖R.history (s::t::l)‖^2 - ‖run (R.ideal t.1) l (R.begin2 s t)‖^2| ≤
      60*l.length*δ := by
  have x : R.begin2 s t ∈ R.patch t.1 :=
    Coupled.outcome (s := t) (Coupled.copied s t.1)
  have q : ‖R.begin2 s t‖ ≤ 1 :=
    ((R.actual t).contracts _).trans (((R.actual s).contracts _).trans
      (by rw [R.W.norm_map,D.unit]))
  have b : ∀ j, ‖R.h t.1-R.h j‖ ≤ √(4*δ) := fun j =>
    Real.le_sqrt_of_sq_le (diameter h _ j)
  rw [R.from2]
  have e := probability (R.aligned (sqrt_nonneg _) b) (sqrt_nonneg _) l x q
  rw [Real.sq_sqrt (by positivity)] at e
  linarith only [e]

end Realization

/-- Linear in the deficit from the recovered extremal fourth moment.
The length here excludes the first two answers, whose joint probability
is already determined by the common compression. -/
theorem stable {δ : ℝ} (p : 0 ≤ δ)
    (h : 1-δ ∈ lowerBounds (averages (kernel R.h)))
    (h' : 1-δ ∈ lowerBounds (averages (kernel R'.h)))
    (s t : X × Bool) (l : List (X × Bool)) :
    |‖R.history (s::t::l)‖^2 - ‖R'.history (s::t::l)‖^2| ≤
      120*l.length*δ := by
  have a : Coupled R R' t.1 (R.begin2 s t) (R'.begin2 s t) :=
    Coupled.outcome (s := t) (Coupled.copied s t.1)
  have y := R.after p h s t l
  have z := R'.after p h' s t l
  rw [(a.constant l).norm] at y
  rw [abs_le] at y z ⊢
  constructor <;> linarith

theorem static_bound [TopologicalSpace X] (a : R.fourth = R'.fourth)
    (dense : ∀ i, Dense {j | D.active i j}) (f : Continuous R.h) (g : Continuous R'.h)
    {δ : ℝ} (p : 0 ≤ δ) (h : 1-δ ∈ lowerBounds (averages (kernel R.h)))
    (s t : X × Bool) (l : List (X × Bool)) :
    |‖R.history (s::t::l)‖^2 - ‖R'.history (s::t::l)‖^2| ≤
      120*l.length*δ := by
  have e := R.agree R' a dense f g
  apply stable p h
  rwa [← e]

end ModularTime.HiddenLine

