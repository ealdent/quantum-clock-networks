import ModularTime.AreaClip

/-! Eliminate unknown gains in the finite-band feasibility problem. The
variable ℓ is the vector of log ratios of reference precisions, c the log
ratio of common scales, and each error can independently move in [-h,h]. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Finset
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] {w r ℓ h : ι → ℝ} {x y c a E : ℝ}

def toll (x : ℝ) := 2*(cosh (x/2)-1)
def box (x a : ℝ) := max (x-a) 0
def bill (w ℓ h : ι → ℝ) (c : ℝ) := ∑ i, w i * toll (box |ℓ i-c| (h i))

theorem toll_le (h : |x| ≤ |y|) : toll x ≤ toll y := by
  have hc : cosh (x/2) ≤ cosh (y/2) := by
    rw [Real.cosh_le_cosh, abs_div, abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  unfold toll
  linarith

theorem price_log {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (ref r 0).price (ref (r*exp x) 0) = toll x := by
  rw [price_ratio hr (by positivity), show r/(r*exp x) = exp (-x) by
    rw [Real.exp_neg]; field_simp, mul_div_cancel_left₀ _ hr.ne']
  unfold toll
  rw [cosh_eq,← neg_div,exp_half,exp_half]
  ring

theorem adjust (x : ℝ) (ha : 0 ≤ a) :
    ∃ b : ℝ, |b| ≤ a ∧ |x-b| = box |x| a := by
  unfold box
  rcases le_total |x| a with h|h
  · exact ⟨x,h, by rw [sub_self,abs_zero,max_eq_right (by linarith)]⟩
  rw [max_eq_left (sub_nonneg.mpr h)]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at h ⊢
    exact ⟨a,(abs_of_nonneg ha).le,abs_of_nonneg (sub_nonneg.mpr h)⟩
  · rw [abs_of_neg (not_le.mp hx)] at h ⊢
    exact ⟨-a,by rw [abs_neg,abs_of_nonneg ha],
      by rw [abs_of_nonpos (by linarith : x - -a ≤ 0)];ring⟩

theorem adjust_lower (hb : |y| ≤ a) : toll (box |x| a) ≤ toll (x-y) := by
  apply toll_le
  unfold box
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (abs_nonneg _)
  linarith only [hb,abs_sub_abs_le_abs_sub x y]

/-- At any common log gain c, a bill at most E is necessary and sufficient
for matching the observed powers of a pair of states within the two budgets. -/
theorem bill_iff (hr : ∀ i, 0 < r i) (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i) :
    bill w ℓ h c ≤ E ↔
      ∃ b U : ι → ℝ, (∀ i, |b i| ≤ h i) ∧ (∀ i, 0 < U i) ∧
        floors w r U ≤ E ∧ floors w (fun i => r i * exp (ℓ i - c - b i)) U ≤ E := by
  have eq (b : ι → ℝ) :
      (∃ U : ι → ℝ, (∀ i, 0 < U i) ∧ floors w r U ≤ E ∧
        floors w (fun i => r i * exp (ℓ i - c - b i)) U ≤ E) ↔
          (∑ i, w i*toll (ℓ i-c-b i)) ≤ E := by
    rw [common_power_iff hr (fun i => mul_pos (hr i) (exp_pos _)) hw]
    simp_rw [price_log (hr _)]
  constructor
  · intro hE
    choose b hb hp using fun i => adjust (ℓ i-c) (hh i)
    have aux : (∑ i, w i*toll (ℓ i-c-b i)) ≤ E := by
      refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (toll_le ?_) (hw i)) hE
      rw [hp]; exact le_abs_self _
    obtain ⟨U,hu,h₁,h₂⟩ := (eq b).mpr aux
    exact ⟨b,U,hb,hu,h₁,h₂⟩
  · rintro ⟨b,U,hb,hu,h₁,h₂⟩
    exact le_trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (adjust_lower (hb i)) (hw i))
      ((eq b).mp ⟨U,hu,h₁,h₂⟩)

/-- Contracting all pairwise differences of log gaps cannot increase
the best achievable bill. The same new center works for every index. -/
theorem contract [Nonempty ι] {v : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hgap : ∀ i j, |v i-v j| ≤ |ℓ i-ℓ j|)
    (c : ℝ) (h : ι → ℝ) :
    ∃ d : ℝ, bill w v h d ≤ bill w ℓ h c := by
  obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun i => v i - |ℓ i-c|) univ_nonempty
  let d := v k - |ℓ k-c|
  have center (i : ι) : |v i-d| ≤ |ℓ i-c| := by
    dsimp [d]
    have hl := hk i (mem_univ _)
    have hu := (le_abs_self _).trans ((hgap k i).trans (abs_sub_le (ℓ k) c (ℓ i)))
    rw [abs_sub_comm c] at hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨d,sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (toll_le ?_) (hw i)⟩
  have aux (u : ℝ) : |box u (h i)| = box u (h i) := abs_of_nonneg (le_max_right _ _)
  rw [aux,aux]
  exact max_le_max (sub_le_sub (center i) le_rfl) le_rfl

end ModularTime.Gowdy.Cov
