import ModularTime.AreaDesign

/-! Existence, uniqueness and comparison of the design radius. Both the
zero-excitation and the exact-gain limits are included. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset Filter
open scoped Topology
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] {x y m T : ℝ} {c a d n : ι → ℝ}

def root (m T : ℝ) (c a d : ι → ℝ) (x : ℝ) :=
  0 < x ∧ ∃ n ∈ feasible m T, IsMaxOn (value d (excess x c a)) (feasible m T) n ∧
    value d (excess x c a) n = 1

theorem uniform (hd : ∀ i, 0 ≤ d i) (hn : n ∈ feasible m T)
    (u v : ι → ℝ) :
    value d u n - value d v n ≤ ∑ i, m * |(u i)^2-(v i)^2| := by
  rw [value,value,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have h₁ : 0 ≤ n i := hn.1.1 i
  have h₂ : n i ≤ m := hn.1.2 i
  have h₃ : 1 ≤ 1+d i*n i := le_add_of_nonneg_right (mul_nonneg (hd i) h₁)
  rw [← sub_div,← mul_sub]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self _) h₁) (zero_le_one.trans h₃)).trans ?_
  exact (div_le_self (mul_nonneg h₁ (abs_nonneg _)) h₃).trans
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))

theorem optimal_continuous (hd : ∀ i, 0 ≤ d i) (c a : ι → ℝ)
    (n : ℝ → ι → ℝ) (hn : ∀ x, n x ∈ feasible m T)
    (ho : ∀ x, IsMaxOn (value d (excess x c a)) (feasible m T) (n x)) :
    Continuous (fun x => value d (excess x c a) (n x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold ContinuousAt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let F (y : ℝ) := ∑ i, m * |(excess y c a i)^2-(excess x c a i)^2|
  have hc : Continuous F := by unfold F excess;fun_prop
  have he : Tendsto F (𝓝 x) (𝓝 0) := by
    simpa [show F x = 0 by simp [F]] using hc.tendsto x
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ he
  intro y
  rw [Real.norm_eq_abs]
  have hu := uniform hd (hn y) (excess y c a) (excess x c a)
  have hv := uniform hd (hn x) (excess x c a) (excess y c a)
  simp_rw [abs_sub_comm ((excess x c a _) ^ 2)] at hv
  unfold F
  have h₁ : value d (excess y c a) (n x) ≤ value d (excess y c a) (n y) := ho y (hn x)
  have h₂ : value d (excess x c a) (n y) ≤ value d (excess x c a) (n x) := ho x (hn y)
  exact abs_le.mpr ⟨by linarith only [hv,h₁],by linarith only [hu,h₂]⟩

theorem growth (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) (c : ι → ℝ)
    (hn : n ∈ feasible m T) (hx : 0 ≤ x) (hy : x ≤ y) :
    y^2 * value d (excess x c a) n ≤ x^2 * value d (excess y c a) n := by
  have hy' := hx.trans hy
  rw [value,value,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have h₁ : 0 ≤ n i := hn.1.1 i
  have h₂ := hd i
  have hu : y*excess x c a i ≤ x*excess y c a i := by
    unfold excess
    rw [mul_max_of_nonneg _ _ hy',mul_max_of_nonneg _ _ hx,mul_zero,mul_zero]
    exact max_le_max (by linarith only [mul_le_mul_of_nonneg_right hy (ha i)]) le_rfl
  have hsq := pow_le_pow_left₀ (mul_nonneg hy' (show 0 ≤ excess x c a i from
    le_max_right _ _)) hu 2
  rw [mul_pow,mul_pow] at hsq
  rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm,mul_left_comm (x^2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h₁) (by positivity)

theorem root.bound (hr : root m T c a d x) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i)
    (hy : 0 ≤ y) (hn : n ∈ feasible m T) (hv : 1 ≤ value d (excess y c a) n) :
    x ≤ y := by
  obtain ⟨_,z,hz,ho,he⟩ := hr
  by_contra! h
  have h₁ := growth ha hd c hn hy h.le
  have h₂ : value d (excess x c a) n ≤ 1 := (show _ ≤ value d (excess x c a) z from
    ho hn).trans_eq he
  nlinarith only [h₁,mul_le_mul_of_nonneg_left hv (sq_nonneg x),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg y),pow_lt_pow_left₀ h hy (by decide : 2 ≠ 0)]

theorem root.unique (hx : root m T c a d x) (hy : root m T c a d y)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) : x = y := by
  obtain ⟨i,hi,_,he⟩ := hx.2
  obtain ⟨j,hj,_,hf⟩ := hy.2
  exact le_antisymm (hx.bound ha hd hy.1.le hj hf.ge) (hy.bound ha hd hx.1.le hi he.ge)


theorem exists_root [Nonempty ι] (hm : 0 < m) (hT : 0 < T)
    (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) :
    ∃! x, root m T c a d x := by
  classical
  choose n hn ho using fun x => maximizer hm.le hT.le hd (excess x c a)
  let F (x : ℝ) := value d (excess x c a) (n x)
  have hF : Continuous F := optimal_continuous hd c a n hn ho
  have h0 : F 0 = 0 := by
    have he (i : ι) : excess 0 c a i = 0 := by
      unfold excess;rw [zero_mul,max_eq_right (by linarith [ha i])]
    simp [F,value,he]
  let i := Classical.arbitrary ι
  let b := min m T
  let z (j : ι) := if j = i then b else 0
  have hb : 0 < b := lt_min hm hT
  have hz : z ∈ feasible m T := by
    refine ⟨⟨fun j => ?_,fun j => ?_⟩,?_⟩
    · change 0 ≤ z j;unfold z;split <;> positivity
    · change z j ≤ m;unfold z;split
      · exact min_le_left _ _
      · exact hm.le
    · simpa [z] using (show b ≤ T from min_le_right _ _)
  let u := √((1+d i*b)/b)
  have hi := hd i
  have hu : 0 < u := by unfold u;positivity
  let y := (a i+u)/c i
  have hy : 0 < y := div_pos (add_pos_of_nonneg_of_pos (ha i) hu) (hc i)
  have he : excess y c a i = u := by
    rw [excess,show y*c i = a i+u by unfold y;rw [div_mul_cancel₀ _ (hc i).ne']]
    simp [max_eq_left hu.le]
  have hval : value d (excess y c a) z = 1 := by
    have eq : value d (excess y c a) z = b*u^2/(1+d i*b) := by
      unfold value
      rw [sum_eq_single i]
      · simp [z,he]
      · intro j _ hj; simp [z,hj]
      · simp
    rw [eq,show u^2 = (1+d i*b)/b from Real.sq_sqrt (by positivity)]
    field_simp
  have htop : 1 ≤ F y := hval.ge.trans (ho y hz)
  obtain ⟨x,hx,heq⟩ := intermediate_value_Icc hy.le hF.continuousOn
    (show (1:ℝ) ∈ Set.Icc (F 0) (F y) from ⟨by linarith,htop⟩)
  have hx' : 0 < x := lt_of_le_of_ne hx.1 (fun e => by rw [← e,h0] at heq;norm_num at heq)
  have hr : root m T c a d x := ⟨hx',n x,hn x,ho x,heq⟩
  exact ⟨x,hr,fun _ h => h.unique hr ha hd⟩

end ModularTime.Gowdy.Design
