import GravOrderedExtension

/-! A coercive polynomial gives a compact exhaustion simultaneously for
all nonnegative real polynomials, including those unbounded in either variable. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial HalfFock.Moments MeasureTheory
open scoped NNReal CompactlySupported
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000

open Filter Topology

def rho : RealPoly := C X + X^2

theorem rho_value (x : K) : atR x rho = (x.1:ℝ) + x.2^2 := by
  simp [rho,atR_def]

theorem rho_nonneg : OnK rho := fun x => by rw [rho_value]; positivity

private theorem box (x : K) (k : ℕ) (h : atR x rho ≤ (k:ℝ)+1) :
    x ∈ Set.Icc 0 ((k:ℝ≥0)+1) ×ˢ Set.Icc (-(k:ℝ)-1) ((k:ℝ)+1) := by
  rw [rho_value] at h
  have hx := x.1.property
  have hk : 0 ≤ (k:ℝ) := by positivity
  refine ⟨⟨zero_le _,NNReal.coe_le_coe.mp ?_⟩,?_,?_⟩
  · simp only [NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    linarith [sq_nonneg x.2]
  · linarith! only [h,hx,hk,sq_nonneg (x.2+1)]
  · linarith! only [h,hx,hk,sq_nonneg (x.2-1)]

def rate (k : ℕ) := 1 / ((k : ℝ)+1)

theorem rate_zero : Tendsto rate atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {p : RealPoly}

def cut (hp : OnK p) (k : ℕ) : C_c(K,ℝ) where
  toFun x := max 0 (atR x p - rate k * atR x (p*rho))
  continuous_toFun := continuous_const.max ((atR_continuous p).sub
    (continuous_const.mul (atR_continuous _)))
  hasCompactSupport' := by
    apply HasCompactSupport.intro
      ((isCompact_Icc (a := 0) (b := (k:ℝ≥0)+1)).prod
        (isCompact_Icc (a := -(k:ℝ)-1) (b := (k:ℝ)+1)))
    intro x hx
    have ht : (k:ℝ)+1 ≤ atR x rho := le_of_not_ge fun h => hx (box x k h)
    have hb : 1 ≤ rate k * atR x rho := by
      rw [rate,one_div,le_inv_mul_iff₀ (by positivity),mul_one]
      exact ht
    apply max_eq_left
    rw [sub_nonpos,map_mul,mul_left_comm]
    exact le_mul_of_one_le_right (hp x) hb

theorem cut_nonneg (hp : OnK p) (k : ℕ) (x : K) : 0 ≤ cut hp k x := le_max_left _ _

theorem cut_mono (hp : OnK p) (x : K) : Monotone (fun k => cut hp k x) := by
  intro k l hkl
  have h : rate l ≤ rate k :=
    one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hkl) le_rfl)
  have he : 0 ≤ atR x (p*rho) := by rw [map_mul]; exact mul_nonneg (hp x) (rho_nonneg x)
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right h he) _)

theorem cut_limit (hp : OnK p) (x : K) :
    Tendsto (fun k => cut hp k x) atTop (𝓝 (atR x p)) := by
  have e : Tendsto (fun k => atR x p - rate k * atR x (p*rho)) atTop (𝓝 (atR x p)) := by
    simpa using (tendsto_const_nhds (x := atR x p)).sub (rate_zero.mul_const (atR x (p*rho)))
  simpa only [max_eq_right (hp x)] using (tendsto_const_nhds (x := (0:ℝ))).max e

#print axioms cut
#print axioms cut_limit
end ADM.Quantum.GravStationary.Ordered
