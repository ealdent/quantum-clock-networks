import GowdySingleNumbers

/-! # Exact excitation scale of a normalized momentum ring -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

theorem pairMass_pos (r : ℝ) (n : ℕ) : 0 ≤ pairMass r n := sq_nonneg _

theorem pair_second {r : ℝ} (hr : 1 ≤ r) :
    HasSum (fun n : ℕ => (n:ℝ)^2 * pairMass r n) ((r^2/4)^2) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,Nat.cast_add,Nat.cast_one,
    zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,pairMass_step]
  simpa only [mul_one] using (pairMass_sum hr).mul_left ((r^2/4)^2)

/-- Exact second moment of the total paired occupation `N=2n`. -/
theorem number_second {r : ℝ} (hr : 1 ≤ r) :
    HasSum (fun n : ℕ => (2*(n:ℝ))^2 * pairMass r n) (r^4/4) := by
  rw [show r^4/4 = 4 * (r^2/4)^2 by ring]
  exact ((pair_second hr).mul_left 4).congr_fun (fun n => by ring)

/-- The higher moment cancels the unknown first moment in this identity. -/
theorem pair_cubic {r : ℝ} (hr : 1 ≤ r) :
    HasSum (fun n : ℕ => ((n:ℝ)-r^2/4)^2 * (n+r^2/4) * pairMass r n) ((r^2/4)^2) := by
  let a := r^2/4
  have hs := pairMass_sum hr
  have h₂ := pair_second hr
  have h₁ : Summable (fun n : ℕ => (n:ℝ) * pairMass r n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (pairMass_pos r n))
      (fun n => ?_) (h₂.summable.add hs.summable)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ)-1)]) (pairMass_pos r n)
  let m := ∑' n : ℕ, (n:ℝ) * pairMass r n
  have h₃ : HasSum (fun n : ℕ => (n:ℝ)^3 * pairMass r n) (a^2 * (m+1)) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,
      zero_pow (by decide : 3 ≠ 0),zero_mul,sub_zero]
    refine ((h₁.hasSum.add hs).mul_left (a^2)).congr_fun (fun n => ?_)
    simp only [Nat.cast_succ]
    dsimp [a]
    linear_combination ((n:ℝ)+1) * pairMass_step r n
  have h := ((h₃.sub (h₂.mul_left a)).sub (h₁.hasSum.mul_left (a^2))).add (hs.mul_left (a^3))
  change HasSum _ (a^2 * (m+1) - a*a^2 - a^2*m + a^3*1) at h
  rw [show a^2 * (m+1) - a*a^2 - a^2*m + a^3*1 = a^2 by ring] at h
  apply h.congr_fun
  intro n
  dsimp [a]
  ring

#print axioms number_second
#print axioms pair_cubic

/-- The total measured occupation divided by launch radius squared
concentrates at one half, with an explicit mean-square bound. -/
theorem number_concentration {r : ℝ} (hr : 1 ≤ r) :
    ∃ e : ℝ, HasSum (fun n : ℕ => (2*(n:ℝ)/r^2-1/2)^2 * pairMass r n) e ∧ e ≤ 1/r^2 := by
  have hp := zero_lt_one.trans_le hr
  let f (n : ℕ) := (2*(n:ℝ)/r^2-1/2)^2 * pairMass r n
  let g (n : ℕ) := 16/r^6 * (((n:ℝ)-r^2/4)^2 * (n+r^2/4) * pairMass r n)
  have hg : HasSum g (1/r^2) := by
    rw [show 1/r^2 = 16/r^6 * (r^2/4)^2 by field_simp; ring]
    exact (pair_cubic hr).mul_left _
  have hb (n : ℕ) : f n ≤ g n := by
    have h : g n - f n = 16/r^6 * (((n:ℝ)-r^2/4)^2 * n * pairMass r n) := by
      dsimp [f,g]
      field_simp
      ring
    have hn := pairMass_pos r n
    exact sub_nonneg.mp (h.symm ▸ (by positivity : 0 ≤ 16/r^6 * (((n:ℝ)-r^2/4)^2 * n * pairMass r n)))
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (sq_nonneg _) (pairMass_pos r n)) hb hg.summable
  exact ⟨_,hf.hasSum,hasSum_le hb hf.hasSum hg⟩

#print axioms number_concentration

end ADM.Gowdy.Single
