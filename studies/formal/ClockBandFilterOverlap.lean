import Formal.ClockBandFilterCollect

/-!
Each starting position supplies a window. A path fixes
a relative displacement within every window. If at fixed
displacement different starting positions give different
coordinates, adding all the windows respects the global
weight bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}
variable {R : I → Path r → Z}


def kernel (d : ℕ) (R : I → Path r → Z) (f : Bool) (i : I) : Form Z where
  toFun v := amplitude d r f (v ∘ R i)
  map_add' a b := map_add (amplitude d r f) (a ∘ R i) (b ∘ R i)
  map_smul' c a := map_smul (amplitude d r f) c (a ∘ R i)

def test (d : ℕ) (R : I → Path r → Z) (f : Bool) := collect (kernel d R f)

def Separate (R : I → Path r → Z) :=
  ∀ a, Function.Injective (fun i => R i a)

theorem one_path (g : Separate R) (a : Path r) (v : Z → ℂ) :
    ∑ i, Complex.normSq (v (R i a)) ≤ weight v := by
  let T := fun i => R i a
  have p := sum_le_sum_of_subset_of_nonneg (f:=fun z => Complex.normSq (v z))
    (subset_univ (univ.image T)) (fun _ _ _ => Complex.normSq_nonneg _)
  rw [sum_image (g a).injOn] at p
  exact p

theorem measured (d : ℕ) (R : I → Path r → Z) (f : Bool) (v : Z → ℂ) :
    mean (test d R f) v = ∑ i, Complex.normSq (amplitude d r f (v ∘ R i)) :=
  mean_sum (kernel d R f) v

theorem all_windows (p : 0 < r) (h : 4*r ≤ d) (g : Separate R) (v : Z → ℂ) :
    mean (test d R true) v + mean (test d R false) v ≤ weight v := by
  rw [measured,measured,← sum_add_distrib]
  apply (sum_le_sum (s:=univ) fun i _ => bound p h (v ∘ R i)).trans
  rw [sum_comm]
  apply le_trans (b := ∑ a : Path r, coeff d a * weight v)
  · refine sum_le_sum fun a _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (one_path g a v) (positive h a)
  rw [← sum_mul,normalized h,one_mul]

end ClockNetwork.BandFilter
