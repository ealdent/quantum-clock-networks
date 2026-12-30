import ScaleTTWave

/-! # Stability of the kinetic cubic under a momentum perturbation

All bounds are pointwise in the spatial variable and independent of the
regulator. Each trace contains 27 scalar products of three entries. -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace LatticeChart
open LatticeCharge (Site)
open LatticeReduced (kineticCubic curvatureCubic dual)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000

/-- A bound on every component at every point of the torus. -/
def WidthBound (A : Tensor R) (a : ℝ) : Prop := ∀ x i j, |eval x (A i j)| ≤ a

namespace WidthBound
variable {A B C : Tensor R} {a b c : ℝ}

theorem nonneg (ha : WidthBound A a) : 0 ≤ a := (abs_nonneg _).trans (ha 0 0 0)

theorem mono (ha : WidthBound A a) (h : a ≤ b) : WidthBound A b :=
  fun x i j => (ha x i j).trans h

theorem add (ha : WidthBound A a) (hb : WidthBound B b) : WidthBound (A+B) (a+b) := by
  intro x i j
  rw [Pi.add_apply,Pi.add_apply,map_add]
  exact (abs_add_le _ _).trans (add_le_add (ha x i j) (hb x i j))

theorem scale (ha : WidthBound A a) (t : ℝ) : WidthBound (t • A) (|t| * a) := by
  intro x i j
  rw [Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (ha x i j) (abs_nonneg _)

private theorem mean_le (f : R) (h : ∀ x, eval x f ≤ a) : avg f ≤ a := by
  by_contra! he
  have hp := avg_pos (avg f • (1 : R) - f) (fun x => by
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
    exact sub_pos.mpr ((h x).trans_lt he))
  rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self] at hp
  exact lt_irrefl _ hp

private theorem abs_mean (f : R) (h : ∀ x, |eval x f| ≤ a) : |avg f| ≤ a := by
  have hp := mean_le (-f) (a := a) fun x => by
    rw [map_neg]
    exact (neg_le_abs _).trans (h x)
  rw [map_neg] at hp
  exact abs_le.mpr ⟨neg_le.mp hp,mean_le f fun x => (le_abs_self _).trans (h x)⟩

private theorem sum_three (f : I → ℝ) (h : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ 3 * a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, a := Finset.sum_le_sum fun i _ => h i
    _ = 3 * a := by simp [I]

theorem trace (ha : WidthBound A a) (hb : WidthBound B b) (hc : WidthBound C c) :
    |waveTrace A B C| ≤ 27 * a * b * c := by
  apply abs_mean
  intro x
  simp only [pair,act,map_sum,map_mul,Finset.mul_sum]
  rw [show 27*a*b*c = 3*(3*(3*(a*(b*c)))) by ring]
  refine sum_three _ fun i => sum_three _ fun j => sum_three _ fun k => ?_
  rw [abs_mul,abs_mul]
  exact mul_le_mul (ha x i j) (mul_le_mul (hb x i k) (hc x k j) (abs_nonneg _) hb.nonneg)
    (by positivity) ha.nonneg

/-- Subtract one momentum slot at a time. There are two traces in each cubic. -/
theorem kinetic_sub {d : ℝ} (ha : WidthBound A a) (hb : WidthBound B b)
    (hc : WidthBound C c) (hd : WidthBound (B-C) d) :
    |kineticCubic A B - kineticCubic A C| ≤ 54 * a * d * (b+c) := by
  have e : kineticCubic A B - kineticCubic A C =
      waveTrace (B-C) A B + waveTrace (B-C) B A +
      (waveTrace C A (B-C) + waveTrace C (B-C) A) := by
    simp only [kineticCubic,waveTrace,act_sub,sub_act,sub_pair,pair_add,pair_sub,map_add,map_sub]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (le_trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hd.trace ha hb) (hd.trace hb ha)))
    ((abs_add_le _ _).trans (add_le_add (hc.trace ha hd) (hc.trace hd ha)))) ?_)
  exact le_of_eq (by ring)

end WidthBound

#print axioms WidthBound.trace
#print axioms WidthBound.kinetic_sub

end ADM.Quantum.ScaleTT
