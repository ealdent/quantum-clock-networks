import Formal.ClockMatchedRead

/-!
The tailored first reader makes a true orbit for any prior on
the winding direction. On a source of the opposite sign the
conditional state is independent of the first label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Complex (I)

def modeRun (a : ℂ) (k : Bool) (n q : ℕ) [NeZero n] [Fact (2 < n)] (s : ℝ) :=
  state (rest n q) (travel k n q) (a * rotation (spacing n) s)

variable (a : ℂ) (p : ℝ) (b k : Bool) (e : (n:ZMod q) ≠ 0)
include e in
theorem mode_solves : Solves (modeRun a k n q) := by
  intro τ x y
  let g := rest n q
  let h := travel k n q
  have w := (((rotate_derivative (spacing n) τ).const_mul a).mul_const
    (projector g h x y)).const_add (projector g g x y + projector h h x y)
  have c := (rotate_derivative (-spacing n) τ).const_mul (conj a)
  have d := (w.add (c.mul_const (projector h g x y))).div_const 2
  unfold modeRun
  rw [generator k e]
  simp only [state,map_mul,flip_time]
  convert d using 1
  unfold g h
  rw [Complex.ofReal_neg]
  ring

def picked (b k : Bool) (n q : ℕ) [NeZero n] [Fact (2 < n)] :=
  modeRun (if b = k then 1 else 0) k n q

omit [NeZero q] in
theorem preferred (t : ZMod n) :
    picked b k n q (instant false t) = selected b k q t := by
  rw [picked,modeRun,read_phase,selected,gate]
  split <;> simp

theorem selected_pair (t : ZMod n) :
    givenAt p (tuned b e) t =
      mix p (selected b false q t) (selected b true q t) := by
  funext x y
  rw [givenAt,unscaled,mix,mix,← tuned_post b false e t,← tuned_post b true e t]
  ring

theorem matched_orbit : Follows (givenAt p (tuned b e)) := by
  let D := fun t => mix p (picked b false n q t) (picked b true n q t)
  have a (t : ZMod n) : D (instant false t) = givenAt p (tuned b e) t := by
    rw [selected_pair]
    unfold D
    rw [preferred,preferred]
  refine ⟨D,mixture_solves p _ _ (mode_solves _ false e) (mode_solves _ true e),?_,
    fun t => ⟨_,a t⟩⟩
  simpa [instant] using a 0

theorem matched_hit (t : ZMod n) :
    (tuned b e).outcome t (givenAt p (tuned b e) t) =
    (↑(1+fraction p b:ℝ):ℂ) / n := by
  rw [selected_pair]
  unfold mix
  rw [Meter.outcome_linear,tuned_hit,tuned_hit]
  cases b <;> simp [fraction] <;> ring

theorem matched_score :
    success p (tuned b e) (tuned b e) = (1+fraction p b)/n := by
  have a (t : ZMod n) :
      (n:ℝ)*((tuned b e).outcome t (unscaled p (tuned b e) t)).re = (1+fraction p b)/n := by
    have k := matched_hit p b e t
    rw [scaled_outcome,← Complex.ofReal_natCast,← Complex.ofReal_div] at k
    have d := congrArg Complex.re k
    simpa [Complex.mul_re] using d
  have d : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply mul_left_cancel₀ d
  rw [success,mul_sum]
  simp only [a,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

end ClockNetwork.Resonance
