import Formal.ClockRayFrameKernel

/-!
The Laplacian kernel equation forces exact phase transport on every occupied edge. Sum the nonnegative squared errors over both orders.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

theorem square (x y p q : ℂ) (h : Complex.normSq p = Complex.normSq q) :
    Complex.normSq (x*p-y*q) =
      Complex.normSq p*Complex.normSq x + Complex.normSq p*Complex.normSq y -
      2*(conj x*(conj p*q*y)).re := by
  rw [Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_mul,← h]
  have g : conj (x * p * conj (y * q)) = conj x * (conj p * q * y) := by
    rw [map_mul,map_mul,starRingEnd_self_apply]
    ring
  rw [← g,Complex.conj_re]
  ring

def err (f g : Y → X → ℂ) (c : Y → ℂ) (i j : Y) :=
  Complex.normSq (c i * dot (f i) (f j) - c j * dot (g i) (g j))

theorem row (p : Paired f g) (h : lap s f g *ᵥ c = 0) (k : i ∈ s) :
    ∑ j ∈ s, err f g c i j =
    ∑ j ∈ s, Complex.normSq (dot (f i) (f j))*Complex.normSq (c j) -
    ∑ j ∈ s, Complex.normSq (dot (f i) (f j))*Complex.normSq (c i) := by
  have e : (conj (c i) * ((degree s f i : ℂ) * c i)).re =
      degree s f i * Complex.normSq (c i) := by
    rw [mul_left_comm,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,
      Complex.ofReal_re]
  simp only [err,square _ _ _ _ (p _ _),sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← Complex.re_sum,harmonic h k,e,← sum_mul]
  rw [degree,if_pos k]
  ring

theorem consistency (p : Paired f g) (h : lap s f g *ᵥ c = 0) :
    ∀ i ∈ s, ∀ j ∈ s, c i * dot (f i) (f j) = c j * dot (g i) (g j) := by
  have z : ∑ i ∈ s, ∑ j ∈ s, err f g c i j = 0 := by
    rw [sum_congr rfl (fun i k => row p h k)]
    rw [sum_sub_distrib,sub_eq_zero,sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [← dual (f i) (f j),Complex.normSq_conj]
  have e (i j : Y) : 0 ≤ err f g c i j := Complex.normSq_nonneg _
  have a := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => e i j))).mp z
  intro i hi j hj
  have b := (sum_eq_zero_iff_of_nonneg (fun j _ => e i j)).mp (a i hi) j hj
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp b)

end ClockNetwork.RayFrame
