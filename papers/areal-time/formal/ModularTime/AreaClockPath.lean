import ModularTime.AreaClockSpectral

/-! A finite path with n links, probability 1/(n+1), and conductance n
on each link. A discrete trace estimate uniform in the mesh size. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph.Path
open Finset Real
set_option maxHeartbeats 1400000

variable {n r s : ℕ} {a b d : ℝ}

def average (n : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range (n+1), (f i)^2) / (n+1:ℝ)
def variation (n : ℕ) (f : ℕ → ℝ) :=
  (n:ℝ) * ∑ i ∈ range n, (f (i+1)-f i)^2

def stretch (n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range n, |(f (i+1))^2-(f i)^2|

theorem osc (hr : r ≤ n) (hs : s ≤ n) (f : ℕ → ℝ) :
    |(f r)^2-(f s)^2| ≤ stretch n f := by
  have h (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
      |(f j)^2-(f i)^2| ≤ stretch n f := by
    rw [← sum_Ico_sub (fun i => (f i)^2) hij]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_range.mpr ((mem_Ico.mp hk).2.trans_le hj)
    · exact fun _ _ _ => abs_nonneg _
  rcases le_total r s with h'|h'
  · rw [abs_sub_comm]
    exact h _ _ h' hs
  exact h _ _ h' hr

theorem mean_osc (hr : r ≤ n) (f : ℕ → ℝ) :
    (f r)^2 ≤ average n f + stretch n f := by
  have h : ∀ i ∈ range (n+1), (f r)^2 - stretch n f ≤ (f i)^2 := by
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    linarith only [(le_abs_self _).trans (osc hr hi' f)]
  have hv := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hv
  have h0 : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [mul_comm] at hv
  exact sub_le_iff_le_add.mp ((le_div_iff₀ h0).mpr hv)

theorem stretch_sq (hn : 1 ≤ n) (f : ℕ → ℝ) :
    stretch n f ^ 2 ≤ 8*average n f*variation n f := by
  let d := fun i => |f (i+1)-f i|
  let e := fun i => |f (i+1)+f i|
  have h : stretch n f = ∑ i ∈ range n, d i*e i := by
    exact sum_congr rfl (fun i _ => by
      unfold d e
      rw [← abs_mul]
      congr 1
      ring)
  rw [h]
  apply (sum_mul_sq_le_sq_mul_sq (range n) d e).trans
  let u := ∑ i ∈ range (n+1), (f i)^2
  have he : (∑ i ∈ range n, (e i)^2) ≤ 4*u := by
    have h1 : (∑ i ∈ range n, (f i)^2) ≤ u := by
      unfold u
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h2 : (∑ i ∈ range n, (f (i+1))^2) ≤ u := by
      unfold u
      rw [sum_range_succ']
      exact le_add_of_nonneg_right (sq_nonneg _)
    apply le_trans (b:=∑ i ∈ range n, (2*(f (i+1))^2+2*(f i)^2))
    · apply sum_le_sum
      intro i _
      rw [show e i = _ from rfl,sq_abs]
      linarith only [sq_nonneg (f (i+1)-f i)]
    · rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith only [h1,h2]
  have hd := sum_nonneg (s:=range n) (fun i _ => sq_nonneg (d i))
  apply le_trans (mul_le_mul_of_nonneg_left he hd)
  have h3 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ u := sum_nonneg (fun _ _ => sq_nonneg _)
  have h5 : 4*u ≤ 8*(u/(n+1:ℝ))*n := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h3 h4]
  apply le_trans (mul_le_mul_of_nonneg_left h5 hd)
  simp only [d,sq_abs,average,variation,u]
  exact le_of_eq (by ring)

theorem floor (hn : 1 ≤ n) (hr : r ≤ n) (f : ℕ → ℝ) (hf : f r = 1) (hb : 0 ≤ b) :
    min 1 √b ≤ 3*(average n f + b*variation n f) := by
  let M := average n f
  let D := variation n f
  let z := min 1 √b
  have hM : 0 ≤ M := by unfold M average; positivity
  have hD : 0 ≤ D := by unfold D variation; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have h1 : z^2 ≤ b := (pow_le_pow_left₀ hz (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hb)
  have h2 : z*stretch n f ≤ 2*(M+b*D) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have h := mul_le_mul h1 (stretch_sq hn f) (sq_nonneg _) hb
    change z^2 * stretch n f ^ 2 ≤ b*(8*M*D) at h
    linarith only [h,sq_nonneg M,sq_nonneg (b*D)]
  have h3 := mean_osc hr f
  rw [hf,one_pow] at h3
  have h4 : z*M ≤ M := mul_le_of_le_one_left hM (min_le_left _ _)
  change z ≤ 3*(M+b*D)
  change 1 ≤ M + stretch n f at h3
  linarith only [h2,h4,mul_le_mul_of_nonneg_left h3 hz,mul_nonneg hb hD]

end ModularTime.Gowdy.ClockGraph.Path
