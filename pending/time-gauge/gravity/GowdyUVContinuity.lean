import GowdyUVLimit

/-!
# Strong continuity on the square-summable phase space

The transformations are real-linear on complex amplitudes. The
off-diagonal coefficient is continuous even in the absolute-sum norm.
These are one-particle statements, prior to any Fock construction.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Set Filter
open scoped Topology
set_option maxHeartbeats 940000

def transform (M : Step) (z : ℂ) := M.alpha*z + M.beta*star z
def evolve (s t : ℝ) (z : ℕ → ℂ) (n : ℕ) := transform (scaled (freq n) s t) (z n)

variable {s t r k u : ℝ}

theorem transform_eq (M : Step) (z : ℂ) :
    transform M z = ⟨M.top z.re z.im, M.bot z.re z.im⟩ := (Step.action M z.re z.im).symm

theorem evolve_identity (hs : 0 < s) (z : ℕ → ℂ) : evolve s s z = z := by
  funext n
  rw [evolve,transform_eq,Step.top,Step.bot,scaled]
  have hk := freq_pos n
  rw [(launch_data hk hs 1 0).1, (launch_data hk hs 0 1).1,
    (launch_data hk hs 1 0).2, (launch_data hk hs 0 1).2]
  simp

theorem evolve_comp (hs : 0 < s) (hr : 0 < r) (ht : 0 < t) (z : ℕ → ℂ) :
    evolve r t (evolve s r z) = evolve s t z := by
  funext n
  have hk := freq_pos n
  let f := launch (freq n) s (z n).re (z n).im
  have e := scaled_action hk hr ht f
  have a := scaled_transfer hk hs hr (z n).re (z n).im
  have b := scaled_transfer hk hs ht (z n).re (z n).im
  unfold f at e
  rw [a.1,a.2,b.1,b.2] at e
  simp only [evolve,transform_eq,e.1,e.2]

theorem scaled_continuous (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    ContinuousAt (fun u => (scaled k s u).alpha) t ∧
    ContinuousAt (fun u => (scaled k s u).beta) t := by
  have ha := (y_deriv (launch k s 1 0) ht).continuousAt
  have hb := (y_deriv (launch k s 0 1) ht).continuousAt
  have hc := (v_deriv (launch k s 1 0) hk ht).continuousAt
  have hd := (v_deriv (launch k s 0 1) hk ht).continuousAt
  simp only [Step.alpha,Step.beta,scaled,Complex.mk_eq_add_mul_I]
  constructor
  · exact (Complex.continuous_ofReal.continuousAt.comp ((ha.add hd).div_const 2)).add
      ((Complex.continuous_ofReal.continuousAt.comp ((hc.sub hb).div_const 2)).mul continuousAt_const)
  · exact (Complex.continuous_ofReal.continuousAt.comp ((ha.sub hd).div_const 2)).add
      ((Complex.continuous_ofReal.continuousAt.comp ((hc.add hb).div_const 2)).mul continuousAt_const)

theorem beta_uniform (hk : 0 < k) (hr : 0 < r) (hrs : r ≤ s) (hrt : r ≤ t) :
    ‖(scaled k s t).beta‖ ≤ excess k r / 2 := by
  refine (beta_bound hk (hr.trans_le hrs) (hr.trans_le hrt)).trans ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold excess
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_min hrs hrt) 2) (by positivity))

theorem beta_continuity (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun u => ∑' n, ‖(scaled (freq n) s u).beta - (scaled (freq n) s t).beta‖)
      (𝓝 t) (𝓝 0) := by
  let R := min s (t/2)
  have hp : 0 < R := lt_min hs (half_pos ht)
  have hR : R ≤ s := min_le_left _ _
  have hT : R < t := (min_le_right _ _).trans_lt (half_lt_self ht)
  have e : ContinuousOn
      (fun u => ∑' n, ‖(scaled (freq n) s u).beta - (scaled (freq n) s t).beta‖) (Ioi R) := by
    refine continuousOn_tsum (fun n u hu => ?_) (summable_excess R) (fun n u hu => ?_)
    · exact (((scaled_continuous (freq_pos n) s (hp.trans hu)).2.sub
        continuousAt_const).norm).continuousWithinAt
    · rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans ?_
      linarith only [beta_uniform (freq_pos n) hp hR (le_of_lt hu),
        beta_uniform (freq_pos n) hp hR hT.le]
  have d := (e.continuousAt (lt_mem_nhds hT)).tendsto
  simpa only [sub_self,norm_zero,tsum_zero] using d

theorem transform_bound (hk : 1 ≤ k) (hr : 0 < r) (hrs : r ≤ s) (hrt : r ≤ t) (z : ℂ) :
    ‖transform (scaled k s t) z‖ ≤ sizeBound r * ‖z‖ := by
  have hp := zero_lt_one.trans_le hk
  let M := scaled k s t
  have hd : M.det = 1 := scaled_det hp (hr.trans_le hrs) (hr.trans_le hrt)
  have he := M.canonical_relation
  rw [hd] at he
  have h : ‖M.alpha‖ ≤ 1+‖M.beta‖ := by
    nlinarith only [he,norm_nonneg M.alpha,norm_nonneg M.beta]
  have hb := beta_uniform hp hr hrs hrt
  have hu := (excess_le hk hr).trans (div_le_self (excess_nonneg _ _) hk)
  have hv : ‖M.alpha‖ + ‖M.beta‖ ≤ sizeBound r := by
    unfold sizeBound
    change ‖M.beta‖ ≤ _ at hb
    linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star,← add_mul]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)

theorem evolve_square (hs : 0 < s) (ht : 0 < t) {z : ℕ → ℂ}
    (hz : Summable (fun n => ‖z n‖ ^ 2)) : Summable (fun n => ‖evolve s t z n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (hz.mul_left (sizeBound (min s t) ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (transform_bound (freq_ge n) (lt_min hs ht)
    (min_le_left _ _) (min_le_right _ _) (z n)) 2

theorem evolve_continuity (hs : 0 < s) (ht : 0 < t) {z : ℕ → ℂ}
    (hz : Summable (fun n => ‖z n‖ ^ 2)) :
    Tendsto (fun u => ∑' n, ‖evolve s u z n - evolve s t z n‖^2) (𝓝 t) (𝓝 0) := by
  let R := min s (t/2)
  have hp : 0 < R := lt_min hs (half_pos ht)
  have hR : R ≤ s := min_le_left _ _
  have hT : R < t := (min_le_right _ _).trans_lt (half_lt_self ht)
  have e : ContinuousOn (fun u => ∑' n, ‖evolve s u z n - evolve s t z n‖^2) (Ioi R) := by
    refine continuousOn_tsum (fun n u hu => ?_) (hz.mul_left ((2*sizeBound R)^2))
      (fun n u hu => ?_)
    · obtain ⟨ha,hb⟩ := scaled_continuous (freq_pos n) s (hp.trans hu)
      have h : ContinuousAt (fun v => evolve s v z n) u :=
        (ha.mul continuousAt_const).add (hb.mul continuousAt_const)
      exact (((h.sub continuousAt_const).norm).pow 2).continuousWithinAt
    · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [mul_assoc,two_mul]
      exact add_le_add (transform_bound (freq_ge n) hp hR (le_of_lt hu) (z n))
        (transform_bound (freq_ge n) hp hR hT.le (z n))
  have d := (e.continuousAt (lt_mem_nhds hT)).tendsto
  simpa using d

#print axioms evolve_identity
#print axioms evolve_comp
#print axioms scaled_continuous
#print axioms beta_uniform
#print axioms beta_continuity
#print axioms transform_bound
#print axioms evolve_square
#print axioms evolve_continuity

end ADM.Gowdy.UV
