import Formal.ClockPhaseAccuracyOverlap

/-!
The square roots of the two outcome probabilities form
a unit vector. Their dot product controls a signed area
and bounds both ordinary errors and leakage from zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseAccuracy
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {u : Z → ℂ} {e : Z → ℂ} {α β γ x y : ℝ}
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


structure Close (δ x y : ℝ) : Prop where
  left : x ∈ Set.Icc (0:ℝ) 1
  right : y ∈ Set.Icc (0:ℝ) 1
  radius : δ ∈ Set.Icc 0 (π/2)
  overlap : cos δ ≤ DualTone.affinity x y

theorem valid (h : State ρ) (g : Effect T) : probability T ρ ∈ Set.Icc (0:ℝ) 1 := by
  have a := Frozen.interval h.positive g
  rw [h.normalized,Complex.one_re] at a
  exact a

theorem controls (g : Effect T) (h : State ρ) (p : δ ∈ Set.Icc 0 (π/2))
    (u : ∀ i, |F i| ≤ δ) :
    Close δ (probability T ρ) (probability T (rotate (twist F) ρ)) :=
  ⟨valid h g,valid (ExchangeRead.rotate_state h (unit F)) g,p,
    arc g h (by linarith [p.2,pi_pos]) u⟩

variable (c : Close δ x y)
include c

theorem sine : 0 ≤ sin δ :=
  sin_nonneg_of_nonneg_of_le_pi c.radius.1 (by linarith [c.radius.2,pi_pos])

theorem control : (cos δ)^2 ≤ (DualTone.affinity x y)^2 :=
  pow_le_pow_left₀ (cos_nonneg_of_mem_Icc
    ⟨by linarith [c.radius.1,pi_pos],c.radius.2⟩) c.overlap _

theorem deviation : |x-y| ≤ sin δ := by
  apply le_of_sq_le_sq _ (sine c)
  rw [sq_abs]
  linarith only [control c,DualTone.tradeoff c.left c.right,sin_sq_add_cos_sq δ]

theorem leakage (e : x = 0) : y ≤ sin δ ^ 2 := by
  have b := control c
  rw [e,DualTone.affinity,sqrt_zero,zero_mul,zero_add,sub_zero,sqrt_one,one_mul,
    sq_sqrt (sub_nonneg.mpr c.right.2)] at b
  linarith only [b,sin_sq_add_cos_sq δ]

def area (x y : ℝ) := √x * √(1-y) - √(1-x) * √y

theorem area_le : |area x y| ≤ sin δ := by
  have a : area x y ^ 2 + DualTone.affinity x y ^ 2 = 1 := by
    rw [area,DualTone.affinity,sub_sq,add_sq,mul_pow,mul_pow,mul_pow,mul_pow,
      sq_sqrt c.left.1,sq_sqrt c.right.1,sq_sqrt (sub_nonneg.mpr c.left.2),
      sq_sqrt (sub_nonneg.mpr c.right.2)]
    ring
  apply le_of_sq_le_sq _ (sine c)
  rw [sq_abs]
  linarith only [control c,a,sin_sq_add_cos_sq δ]

def floorRate (δ x : ℝ) :=
  (max 0 (√x * cos δ - √(1-x) * sin δ)) ^ 2

theorem lower : floorRate δ x ≤ y := by
  have a : √y = √x * DualTone.affinity x y - √(1-x) * area x y := by
    rw [DualTone.affinity,area]
    linear_combination -√y * sq_sqrt c.left.1 - √y * sq_sqrt (sub_nonneg.mpr c.left.2)
  have b : √x * cos δ - √(1-x) * sin δ ≤ √y := by
    conv_rhs => rw [a]
    exact sub_le_sub (mul_le_mul_of_nonneg_left c.overlap (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (area_le c)) (sqrt_nonneg _))
  exact (pow_le_pow_left₀ (le_max_left 0 _) (max_le (sqrt_nonneg _) b) 2).trans_eq
    (sq_sqrt c.right.1)

theorem both : y ∈ Set.Icc (floorRate δ x) (1-floorRate δ (1-x)) := by
  have b : Close δ (1-x) (1-y) := by
    refine ⟨⟨sub_nonneg.mpr c.left.2,sub_le_self _ c.left.1⟩,
      ⟨sub_nonneg.mpr c.right.2,sub_le_self _ c.right.1⟩,c.radius,?_⟩
    rw [DualTone.affinity,sub_sub_cancel,sub_sub_cancel,add_comm]
    exact c.overlap
  exact ⟨lower c,by linarith only [lower b]⟩

end ClockNetwork.PhaseAccuracy
