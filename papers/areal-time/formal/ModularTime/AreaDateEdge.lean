import ModularTime.AreaDateDiscrete

/-! Clamp the phase at either end of the window. The resulting edge ratio is
trigonometric inside and constant on each of the two tails. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {b d z : ℝ} {i k N : ℕ}

def ratio (d z : ℝ) := cos (z+d)/cos (z-d)
def edge (b d : ℝ) (k i : ℕ) :=
  ratio d (max (-b) (min b (2*d*((i:ℝ)-k)-b)))
def barrier (b d : ℝ) := ratio d b + 1/ratio d b - 2

theorem cos_pair (hz : z ∈ Set.Icc (-b) b) (hd : 0 < d) (ha : b+d < π/2) :
    0 < cos (z+d) ∧ 0 < cos (z-d) := by
  constructor <;> apply cos_pos_of_mem_Ioo <;> constructor <;>
    linarith only [hz.1,hz.2,hd,ha]

theorem edge_positive (hb : 0 < b) (hd : 0 < d) (ha : b+d < π/2) (k i : ℕ) :
    0 < edge b d k i := by
  have hz : max (-b) (min b (2*d*((i:ℝ)-k)-b)) ∈ Set.Icc (-b) b :=
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  exact div_pos (cos_pair hz hd ha).1 (cos_pair hz hd ha).2

theorem edge_before (b : ℝ) (hd : 0 < d) (hi : i ≤ k) :
    edge b d k i = 1/ratio d b := by
  have h : 2*d*((i:ℝ)-k)-b ≤ -b := by
    have hc : (i:ℝ) ≤ k := by exact_mod_cast hi
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*d by positivity)
      (sub_nonpos.mpr hc)]
  rw [edge,max_eq_left ((min_le_right _ _).trans h),ratio,ratio,
    show -b+d = -(b-d) by ring,show -b-d = -(b+d) by ring,cos_neg,cos_neg,one_div,inv_div]

theorem edge_after (hd : 0 < d) (hb : 0 < b) (hn : d*N=b) (hi : k+N ≤ i) :
    edge b d k i = ratio d b := by
  have h : b ≤ 2*d*((i:ℝ)-k)-b := by
    have hc : (k:ℝ)+N ≤ i := by exact_mod_cast hi
    linarith only [hn,mul_le_mul_of_nonneg_left hc hd.le]
  rw [edge,min_eq_left h,max_eq_right (show -b ≤ b by linarith)]

theorem edge_in (hd : 0 < d) (hn : d*N=b) (h0 : k ≤ i) (hi : i ≤ k+N) :
    edge b d k i = ratio d (2*d*((i:ℝ)-k)-b) := by
  have ha : (k:ℝ) ≤ i := by exact_mod_cast h0
  have hc : (i:ℝ) ≤ k+N := by exact_mod_cast hi
  have h1 : -b ≤ 2*d*((i:ℝ)-k)-b := by
    linarith only [mul_le_mul_of_nonneg_left ha hd.le]
  have h2 : 2*d*((i:ℝ)-k)-b ≤ b := by
    linarith only [hn,mul_le_mul_of_nonneg_left hc hd.le]
  rw [edge,min_eq_right h2,max_eq_right h1]

theorem ratio_add (d z : ℝ) (hc : cos (z+d) ≠ 0) :
    1/ratio d z + ratio d (z+2*d) = 2*cos (2*d) := by
  rw [ratio,ratio,one_div,inv_div,show z+2*d-d=z+d by ring,
    show z+2*d+d=z+d+2*d by ring,show z-d=z+d-2*d by ring,
    ← add_div,cos_add (z+d) (2*d),cos_sub (z+d) (2*d)]
  field_simp
  ring

end ModularTime.Gowdy.HistoryReader.Date
