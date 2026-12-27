import Formal.ClockOddFlipSource

/-!
On hardware with energies zero and one, swapping the populations of two unequal, occupied levels reverses the calibration sign while preserving a genuine short-delay signal for each source.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddFlip
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed)
open UnitaryClock (Model embed drive)
open ToneRead (spin)
open scoped ComplexConjugate Matrix
open Filter Topology
variable {X I : Type} [Fintype X] [Fintype I] {J : Type}
variable {f g : J → X → ℂ} {c : J → ℂ}
variable {U V : Mat X} {C : Model U} {x y : X → ℂ} {s t b : ℝ}
variable {p q F G : X → ℝ} {d : I → ℝ}
variable {W R : Mat (X × X)} {M₀ : Operator (I → X × X)}
variable {a u v : ℝ}

def binary : Fin 2 → ℝ := ![0,1]
def weights (t : ℝ) : Fin 2 → ℝ := ![1-t,t]

theorem bounded : UnitaryClock.Levels binary := by
  intro i
  fin_cases i <;> norm_num [binary] <;> linarith [Real.pi_gt_three]

def clock := diagonal bounded
def qubit (t : ℝ) := vector (weights t)

theorem nonnegative (w : 0 ≤ t) (b : t ≤ 1) : ∀ i, 0 ≤ weights t i := by
  intro i
  fin_cases i <;> simp [weights,w,b]

theorem sum (t : ℝ) : ∑ i, weights t i = 1 := by
  simp [Fin.sum_univ_two,weights]

theorem ready (w : 0 ≤ t) (b : t ≤ 1) : dot (qubit t) (qubit t) = 1 :=
  unit (nonnegative w b) (sum t)

theorem reflects (w : 0 ≤ t) (b : t ≤ 1) : Opposite clock (qubit t) (qubit (1-t)) := by
  rw [opposite,levels,levels,qubit,qubit,clock,probability bounded (nonnegative w b),
    probability bounded (nonnegative (sub_nonneg.mpr b) (sub_le_self 1 w))]
  change OddLag.mass (weights t) (OddLag.center (weights t) binary) =
    OddLag.mass (weights (1-t)) (-OddLag.center (weights (1-t)) binary)
  funext a
  simp [OddLag.mass,sum_filter,Fin.sum_univ_two,OddLag.center,OddLag.mean,binary,weights,add_comm]

theorem third (t : ℝ) :
    OddLag.moment (weights t) (OddLag.center (weights t) binary) 3 = (1-2*t)*t*(1-t) := by
  simp [OddLag.moment,Fin.sum_univ_two,OddLag.center,OddLag.mean,binary,weights]
  ring

theorem asymmetric (w : 0 < t) (b : t < 1) (r : t ≠ 1/2) :
    ¬ OddLag.Balanced clock (qubit t) := by
  apply ((model bounded (nonnegative w.le b.le) (sum t)).2).mpr
  refine ⟨1,?_,?_⟩
  · intro j a
    have e : j=0 := by omega
    subst j
    exact OddLag.centered binary (sum t)
  change OddLag.moment (weights t) (OddLag.center (weights t) binary) 3 ≠ 0
  rw [third]
  exact mul_ne_zero (mul_ne_zero (by intro h;apply r;linarith) w.ne') (sub_pos.mpr b).ne'

theorem separation (w : 0 < t) (b : t < 1) (r : t ≠ 1/2) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), ShellSign.Detectable clock (qubit t)
      (OddPower.dates (OddPower.three 1 1) s) (-(OddPower.dates (OddPower.three 1 1) s)) ∧
      ShellSign.Detectable clock (qubit (1-t)) (OddPower.dates (OddPower.three 1 1) s)
        (-(OddPower.dates (OddPower.three 1 1) s))) ∧
    ∀ (I : Type) (_ : Fintype I) (d : I → ℝ) M a b, ∃ W, Allowed (UnitaryClock.total clock) W ∧
      mixture clock (qubit t) (qubit (1-t)) (1/2) d M a b W ≤ 1/2 := by
  have p := sub_pos.mpr b
  have q := sub_lt_self 1 w
  exact ⟨(OddPower.sufficiently_small (ready w.le b.le) (asymmetric w b r)
    zero_lt_one zero_lt_one).and (OddPower.sufficiently_small (ready p.le q.le)
      (asymmetric p q (by intro h;apply r;linarith)) zero_lt_one zero_lt_one),
    fun _ _ d M a z => block (reflects w.le b.le) d M a z⟩

end ClockNetwork.OddFlip
