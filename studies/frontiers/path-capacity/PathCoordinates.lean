import Frontiers.path_capacity.extensions.MomentRules
import Frontiers.path_capacity.extensions.EntropyContinuity

/-! Store d² real coordinates for a trace-one Hermitian matrix and
one score. Add the score to a single diagonal entry. For each off-diagonal
pair, real + imaginary and real - imaginary determine both parts. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {T : Type} [TopologicalSpace T] {d : ℕ}

structure Source (T : Type) [TopologicalSpace T] (d : ℕ) where
  state : T → CMat (Fin d)
  ps : ∀ t, (state t).PosSemidef
  tr : ∀ t, (state t).trace = 1
  regular : Continuous state

namespace Source
variable (R : Source T d)

def entropy (x : T) := vNEntropy (R.ps x).isHermitian

theorem entropy_cont : Continuous R.entropy := continuous_entropy R.ps R.tr R.regular

def sample {n : ℕ} (t : Fin n → T) : Ensemble n (Fin d) where
  state := R.state ∘ t
  ps _ := R.ps _
  tr _ := R.tr _

def plus (i j : Fin d) (x : T) := (R.state x i j).re + (R.state x i j).im

theorem minus (i j : Fin d) (x : T) :
    R.plus j i x = (R.state x i j).re - (R.state x i j).im := by
  rw [plus,← (R.ps x).isHermitian.apply j i,Complex.star_def,Complex.conj_re,
    Complex.conj_im,sub_eq_add_neg]

variable [NeZero d]

def coordinates (x : T) (k : Fin d × Fin d) :=
  R.plus k.1 k.2 x + if k = (0,0) then R.entropy x else 0

theorem coordinates_cont : Continuous R.coordinates := by
  apply continuous_pi
  intro k
  have q := R.regular.matrix_elem k.1 k.2
  have h : Continuous (R.plus k.1 k.2) :=
    (Complex.continuous_re.comp q).add (Complex.continuous_im.comp q)
  unfold coordinates
  split
  · exact h.add R.entropy_cont
  · exact h.add continuous_const

theorem diagonal_sum (x : T) : (∑ i, R.coordinates x (i,i)) = 1 + R.entropy x := by
  have z (i : Fin d) : (R.state x i i).im = 0 := by
    have e := congrArg Complex.im ((R.ps x).isHermitian.apply i i)
    rw [Complex.star_def,Complex.conj_im] at e
    linarith
  have k := congrArg Complex.re (R.tr x)
  simp only [trace,diag_apply,Complex.re_sum,Complex.one_re] at k
  simp [coordinates,plus,z,k,sum_add_distrib]

variable [MeasurableSpace T] {μ : Measure T} {n : ℕ} {p : Fin n → ℝ} {t : Fin n → T}

def recorded (μ : Measure T) (t : Fin n → T) (p : Fin n → ℝ) : Prop :=
  ∀ k, Match μ t p (fun x => R.coordinates x k)

theorem read_entropy [IsProbabilityMeasure μ] (a : R.recorded μ t p) (sp : ∑ i, p i = 1) :
    Match μ t p R.entropy := by
  have e := Match.sum (fun i => a (i,i))
  have v := e.sub (Match.const sp 1)
  simpa only [diagonal_sum,add_sub_cancel_left] using v

theorem read_plus [IsProbabilityMeasure μ] (a : R.recorded μ t p) (sp : ∑ i, p i = 1)
    (i j : Fin d) : Match μ t p (R.plus i j) := by
  have k := a (i,j)
  by_cases e : (i,j) = ((0,0) : Fin d × Fin d)
  · simpa only [coordinates,if_pos e,add_sub_cancel_right] using
      k.sub (R.read_entropy a sp)
  · simpa only [coordinates,if_neg e,add_zero] using k

end Source
end
end PathMoments
