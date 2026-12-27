import Formal.ClockRegisterTime

/-!
Perfect synchronization in the two banks. All labels are
used, both conditional waves satisfy their own equations, and
every value of d uses the same one-ring operator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)

def readA (d : ℕ) [NeZero d] := direct (left P d)
def readB (d : ℕ) [NeZero d] := inverse (right P d)
def waveA (d : ℕ) [NeZero d] := pathAt (left P d) (fun k => total d δ - level δ k)
def waveB (d : ℕ) [NeZero d] := pathAt (right P d) (level δ)
def densityA (d : ℕ) [NeZero d] (τ : ℝ) := projector (waveA P d τ) (waveA P d τ)
def densityB (d : ℕ) [NeZero d] (τ : ℝ) := projector (waveB P d τ) (waveB P d τ)
def swapWave {X : Type} (w : X × X → ℂ) (z : X × X) := w (Prod.swap z)

theorem first_runs : Schrodinger (copies G (Slots d)) (waveA P d) :=
  solves _ _ _ _ (fun k => left_energy k P)

theorem second_runs : Schrodinger (copies G (Slots d)) (waveB P d) :=
  solves _ _ _ _ (fun k => right_energy k P)

theorem swapped : swapWave (prepared P d) = shared (right P d) (left P d) := by
  funext z
  refine sum_congr rfl fun k _ => ?_
  change amp d * ((left P d).vec k z.2 * (right P d).vec k z.1) = _
  rw [mul_comm ((left P d).vec k z.2)]; rfl

variable (t j : ZMod d)

theorem readings :
    (readB P d).detector.outcome j
      ((readA P d).detector.post t (Function.curry (prepared P d))) =
      if t = j then 1/(d:ℂ) else 0 :=
  joint_table (left P d) (right P d) t j

theorem first_fair :
    ∑ j, (readB P d).detector.outcome j
      ((readA P d).detector.post t (Function.curry (prepared P d))) = 1/(d:ℂ) :=
  fair_label (left P d) (right P d) t

theorem second_fair :
    ∑ t, (readB P d).detector.outcome j
      ((readA P d).detector.post t (Function.curry (prepared P d))) = 1/(d:ℂ) := by
  simp [readings]

variable (h : 0 < δ)
include h

theorem second_tick :
    conditionedMatrix (readA P d) (prepared P d) t = densityB P d (tick δ t) := by
  rw [densityB,waveB,right_sample δ t h,same_projector]
  exact sample_exact _ _ _

theorem first_tick :
    conditionedMatrix (readB P d) (swapWave (prepared P d)) t = densityA P d (tick δ t) := by
  rw [densityA,waveA,left_sample δ t h,same_projector]
  have eq : swapWave (prepared P d) = shared (readB P d) (readA P d) := by
    rw [prepared,← time_decomposition]
    funext z
    refine sum_congr rfl fun k _ => ?_
    change amp d * ((readA P d).vec k z.2 * (readB P d).vec k z.1) = _
    rw [mul_comm ((readA P d).vec k z.2)]; rfl
  rw [eq]
  funext x y
  rw [conditionedMatrix,post_matrix,← mul_assoc,
    mul_one_div_cancel (by exact_mod_cast NeZero.ne d),one_mul]
  rfl

theorem synchronized :
    weight (prepared P d) = 1 ∧
    Eigen (independentOp (copies G (Slots d))) (total d δ) (prepared P d) ∧
    DensityRun (copies G (Slots d)) (densityA P d) ∧
    DensityRun (copies G (Slots d)) (densityB P d) ∧
    0 < interval δ d ∧
    (∀ t, conditionedMatrix (readA P d) (prepared P d) t = densityB P d (tick δ t)) ∧
    (∀ t, conditionedMatrix (readB P d) (swapWave (prepared P d)) t = densityA P d (tick δ t)) ∧
    (∀ t j, (readB P d).detector.outcome j (densityB P d (tick δ t)) =
      if t = j then 1 else 0) :=
  ⟨shared_unit _ _,sharp P,projector_run _ _ (first_runs P),projector_run _ _ (second_runs P),
    interval_pos δ h,fun t => second_tick P t h,fun t => first_tick P t h,
    fun t j => by rw [← second_tick P t h]; exact perfect _ _ t j⟩

end ClockNetwork.Register
