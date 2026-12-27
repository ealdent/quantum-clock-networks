import Formal.ClockOddPowerProduct

/-!
On any list of real offsets the mean energy drops out of each permutation product. The imaginary part at short delays has a coefficient determined by a sum of odd powers of oriented gaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

def dates (d : I → ℝ) (t : ℝ) (i : I) := d i*t

def cycle (C : Model U) (x : X → ℂ) (d : I → ℝ) (σ : Equiv.Perm I) (t : ℝ) :=
  loopValue σ (ShellSign.list C x (dates d t))

def factor (m : ℕ) (d : I → ℝ) (σ : Equiv.Perm I) :=
  ∑ i, (d i-d (σ i))^m

theorem erase (p f : X → ℝ) (d : I → ℝ) (σ : Equiv.Perm I) :
    ∏ i, OddLag.phase p f (d i-d (σ i)) = 1 := by
  have e : ∏ i, conj (OddLag.phase p f (d (σ i))) = ∏ i, conj (OddLag.phase p f (d i)) :=
    Equiv.prod_comp σ (fun i => conj (OddLag.phase p f (d i)))
  simp only [OddLag.increment,prod_mul_distrib,e]
  rw [← prod_mul_distrib]
  simp [← Complex.normSq_eq_conj_mul_self,OddLag.unit_phase]

theorem centered (C : Model U) (x : X → ℂ) (d : I → ℝ) (σ : Equiv.Perm I) (t : ℝ) :
    cycle C x d σ t = ∏ i, OddLag.wave (OddLag.weight C x)
      (center (OddLag.weight C x) C.F) ((d i-d (σ i))*t) := by
  unfold cycle loopValue
  simp only [OddLag.dates,OddLag.centered_wave _ C.F,prod_mul_distrib,erase,one_mul,dates,
    sub_mul]

theorem response (e : dot x x = 1)
    (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) k)
    (d : I → ℝ) (σ : Equiv.Perm I) :
    Signal (2*k+1) (cycle C x d σ)
      (scale (OddLag.weight C x) (center (OddLag.weight C x) C.F) k * factor (2*k+1) d σ) := by
  rw [show cycle C x d σ = _ from funext (centered C x d σ),factor,mul_sum]
  exact product _ _ _ (fun i => term_signal h (OddLag.normalized C e) (d i-d (σ i)))

theorem reverse (C : Model U) (x : X → ℂ) (d : I → ℝ) (σ : Equiv.Perm I) (t : ℝ) :
    loopValue σ (ShellSign.list C x (-(dates d t))) = conj (cycle C x d σ t) := by
  simp only [cycle,loopValue,OddLag.dates,Pi.neg_apply,map_prod]
  apply prod_congr rfl
  intro i _
  rw [neg_sub_neg,← neg_sub,OddLag.negative]

end ClockNetwork.OddPower
