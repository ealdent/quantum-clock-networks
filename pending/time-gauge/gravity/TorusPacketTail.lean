import TorusPacketMass

/-! # A single tail estimate valid simultaneously for all invariant miss tests -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}

/-- All bounded invariant tests supported outside U have small expectation
in one and the same exactly neutral state. U itself need not be invariant. -/
def Controls (U : Set Labels) (h η : ℝ) (ψ : ↥neutral) : Prop :=
  ∀ (f : Labels → ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1)
    (_ : ∀ j : I, Invariant (component j) f) (_ : ∀ y, 0 ≤ f y),
    (∀ y, Real.sqrt h • y ∈ U → f y = 0) →
      (⟪ψ.val,operator f hf hb ψ.val⟫_ℂ).re ≤ η

/-- A finite open cylinder around a center sits inside U. -/
def Fits (z : Mode S → ℂ) (U : Set Labels) : Prop :=
  ∃ δ > 0, ∀ y : Labels, ‖z - y ∘ embed S‖ < δ → y ∈ U

def far (z : Mode S → ℂ) (r : ℝ) (x : Mode S → ℂ) : ℝ :=
  if r ≤ ‖z-x‖ then 1 else 0

theorem far_measurable (z : Mode S → ℂ) (r : ℝ) : Measurable (far z r) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_const.sub measurable_id).norm)
    measurable_const measurable_const

theorem far_bound (z : Mode S → ℂ) (r : ℝ) (x : Mode S → ℂ) : |far z r x| ≤ 1 := by
  unfold far
  split <;> norm_num

def tail (z : Mode S → ℂ) (r : ℝ) : ℝ :=
  ∫ x, far z r x * Real.exp (-(∑ i, ‖z i - x i‖^2)) ∂area (Mode S)

theorem tail_translate (z w : Mode S → ℂ) (r : ℝ) : tail z r = tail w r := by
  let F := fun y : Mode S → ℂ =>
    (if r ≤ ‖y‖ then (1:ℝ) else 0) * Real.exp (-(∑ i, ‖y i‖^2))
  rw [tail,tail,area_integral,area_integral]
  congr 1
  exact (integral_sub_left_eq_self F volume z).trans (integral_sub_left_eq_self F volume w).symm

theorem tail_decay (S : Finset Site) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => Ray.penalty S n *
      tail (S:=S) 0 (δ * Real.sqrt (n:ℝ))) atTop (𝓝 0) := by
  refine (Ray.tail_limit (0 : Mode S → ℂ) hδ).congr fun n => ?_
  exact congrArg (fun r => Ray.penalty S n * r) (tail_translate _ _ _)

theorem dominates {z : Mode S → ℂ} {U : Set Labels} {δ : ℝ}
    (hδ : 0 < δ) (hu : ∀ y : Labels, ‖z - y ∘ embed S‖ < δ → y ∈ U)
    {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 0 < q)
    {f : Labels → ℝ} (hb : ∀ y, |f y| ≤ 1)
    (hf : ∀ y, Real.sqrt h • y ∈ U → f y = 0) (y : Labels) :
    f y ≤ far (center z h) (δ * Real.sqrt (rounds q h:ℝ)) (y ∘ embed S) := by
  unfold far
  split
  · exact (le_abs_self _).trans (hb _)
  rename_i hnear
  have hr := Real.sqrt_pos.mpr hh
  have hl : Real.sqrt h * Real.sqrt (rounds q h : ℝ) ≤ 1 := by
    rw [← Real.sqrt_mul hh.le,Real.sqrt_le_one]
    exact (mul_le_mul_of_nonneg_left (rounds_bound hq hh) hh.le).trans_eq (mul_inv_cancel₀ hh.ne')
  have he : ‖z - (Real.sqrt h • y) ∘ embed S‖ < δ := by
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hnear) hr
    have hsub : Real.sqrt h * (δ * Real.sqrt (rounds q h:ℝ)) ≤ δ :=
      (mul_left_comm _ _ _).le.trans (mul_le_of_le_one_right hδ.le hl)
    have he := hlt.trans_le hsub
    nth_rw 1 [← Real.norm_of_nonneg hr.le] at he
    rw [← norm_smul,smul_sub,center,smul_inv_smul₀ hr.ne'] at he
    exact he
  exact (hf y (hu _ he)).le

#print axioms tail_translate
#print axioms tail_decay
#print axioms dominates

end ADM.Quantum.AntiWick.Infinite.Packet
