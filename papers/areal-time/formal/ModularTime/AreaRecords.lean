import ModularTime.AreaAffinity
import ModularTime.AreaCoherence

/-! An adaptive protocol with a bounded number of coherent interactions
per block. Use zero mass padding to put all the finite levels on one
index type. No likelihood ratio bound is required. -/
noncomputable section
namespace ModularTime.Gowdy.Meter
open Finset Real
set_option maxHeartbeats 750000

/-- Accumulated amplification is charged within a block only. -/
theorem within_block {R : ℕ} (hr : 0 < R) (d a : ℕ → ℝ) (h0 : d 0 = 0)
    (ha : ∀ t < R, 0 ≤ a t)
    (h : ∀ t < R, d (t+1) ≤ (1+1/(R:ℝ))*d t + a t) :
    d R ≤ exp 1 * ∑ t ∈ range R, a t := by
  let b := exp (1/(R:ℝ))
  have hb : 1+1/(R:ℝ) ≤ b := by simpa only [add_comm] using Real.add_one_le_exp (1/(R:ℝ))
  have hp : 1 ≤ b := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(R:ℝ))).trans hb
  have aux (k : ℕ) (hk : k ≤ R) : d k ≤ b^k * ∑ t ∈ range k, a t := by
    induction k with
    | zero => simp [h0]
    | succ n ih =>
      have hn : n < R := hk
      have ha' : 0 ≤ ∑ t ∈ range n, a t :=
        sum_nonneg fun i hi => ha i ((mem_range.mp hi).trans hn)
      have hpow : 1 ≤ b^(n+1) := one_le_pow₀ hp
      rw [sum_range_succ,mul_add]
      apply le_trans (h n hn)
      apply add_le_add _ (le_mul_of_one_le_left (ha n hn) hpow)
      apply le_trans (mul_le_mul_of_nonneg_left (ih hn.le) (by positivity : 0 ≤ 1+1/(R:ℝ)))
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (mul_nonneg (pow_nonneg (by linarith : 0 ≤ b) _) ha')
  have hR : (R:ℝ) ≠ 0 := by positivity
  have he : b ^ R = exp 1 := by
    unfold b
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  simpa only [he] using aux R le_rfl

namespace Record
variable {I : Type*} [Fintype I] [DecidableEq I] {R : ℕ}

structure Transition (x y : I → Record) (R : ℕ) where
  parent : I → I
  c : I → ℂ
  hc : ∀ i, ‖c i‖ ≤ 1
  hp : ∀ i, ∑ k with parent k = i, (y k).p = (x i).p
  hq : ∀ i, ∑ k with parent k = i, (y k).q = (x i).q
  hz : ∀ i, ∑ k with parent k = i, (y k).z = (x i).z * c i
  d : I → ℕ → ℝ
  cost : I → ℕ → ℝ
  start : ∀ i, d i 0 = 0
  finish : ∀ i, d i R = 2 - 2*(c i).re
  pos : ∀ i t, t < R → 0 ≤ cost i t
  step : ∀ i t, t < R → d i (t+1) ≤ (1+1/(R:ℝ))*d i t + cost i t

def charge {x y : I → Record} (a : Transition x y R) :=
  ∑ i, min (x i).p (x i).q * ∑ t ∈ range R, a.cost i t

theorem one_block {x y : I → Record} (hr : 0 < R) (a : Transition x y R) :
    ∑ i, (x i).aff - ∑ i, (y i).aff ≤ 2 * exp 1 * charge a := by
  have h (i : I) : (x i).aff - ∑ k with a.parent k = i, (y k).aff ≤
      2 * exp 1 * (min (x i).p (x i).q * ∑ t ∈ range R, a.cost i t) := by
    apply le_trans ((x i).refine _ y (a.c i) (a.hc i) (a.hp i) (a.hq i) (a.hz i))
    rw [← a.finish i]
    apply le_trans (mul_le_mul_of_nonneg_left
      (within_block hr _ _ (a.start i) (a.pos i) (a.step i))
      (mul_nonneg (by norm_num) (le_min (x i).hp (x i).hq)))
    exact le_of_eq (by ring)
  have h' := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_sub_distrib,sum_fiberwise,← mul_sum] at h'
  exact h'

/-- No extra factor for the number of blocks or the depth of the
classical adaptive tree. -/
theorem history (hr : 0 < R) (x : ℕ → I → Record)
    (a : ∀ t, Transition (x t) (x (t+1)) R) (h0 : ∑ i, (x 0 i).aff = 1) (n : ℕ) :
    1 - ∑ i, (x n i).aff ≤ 2 * exp 1 * ∑ t ∈ range n, charge (a t) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ,mul_add]
    linarith only [ih,one_block hr (a n)]

theorem loss (r : Record) (x y g : ℝ) :
    r.aff * (x-y)^2 ≤ 2 * (r.p*(g-x)^2 + r.q*(g-y)^2) := by
  unfold aff
  rcases r.nonneg.eq_or_lt with h|h
  · obtain ⟨hp,hq,_⟩ := r.null h.symm
    simp [← h,hp,hq]
  field_simp
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right r.gram (sq_nonneg (x-y)),
    sq_nonneg (r.p*(g-x) + r.q*(g-y))]

omit [DecidableEq I] in
/-- A direct squared risk bound, without first rounding to a test. -/
theorem risk (r : I → Record) (x y : ℝ) (g : I → ℝ) :
    (∑ i, (r i).aff) * (x-y)^2 / 4 ≤
      max (∑ i, (r i).p * (g i-x)^2) (∑ i, (r i).q * (g i-y)^2) := by
  have h := sum_le_sum (s:=univ) (fun i _ => (r i).loss x y (g i))
  rw [← sum_mul,← mul_sum,sum_add_distrib] at h
  generalize ∑ i, (r i).p * (g i-x)^2 = p at *
  generalize ∑ i, (r i).q * (g i-y)^2 = q at *
  linarith only [h,le_max_left p q,le_max_right p q]

end Record
end ModularTime.Gowdy.Meter
