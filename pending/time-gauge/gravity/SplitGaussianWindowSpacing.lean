import SplitGaussianPulse

/-! # Many microscopic translations with small mutual overlaps -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}

variable {R D η : ℝ} {n : ℕ} {K : Set H}


private theorem gaussian_delay (hV : 0 < V) (R : ℝ) (hη : 0 < η) :
    ∃ D > 0, ∀ t : ℝ, D ≤ |t| → Real.exp (-V*t^2/2) * R^2 < η := by
  have ht : Tendsto (fun t : ℝ => (-V*t^2/2)) atTop atBot :=
    ((tendsto_pow_atTop (n:=2) (by decide)).const_mul_atTop_of_neg
      (neg_neg_of_pos hV)).atBot_div_const (by norm_num)
  have hh := (Real.tendsto_exp_atBot.comp ht).mul_const (R^2)
  rw [zero_mul] at hh
  obtain ⟨d,hd⟩ := eventually_atTop.mp (hh.eventually_lt_const hη)
  refine ⟨max d 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro t hdt
  simpa only [Function.comp_def,sq_abs] using hd |t| ((le_max_left _ _).trans hdt)

private theorem discrete_spacing {i k : ℕ} (hik : i ≠ k) (hD : 0 < D) :
    D ≤ |((i:ℝ)-k)*D| := by
  rw [abs_mul,abs_of_pos hD]
  apply le_mul_of_one_le_left hD.le
  rcases lt_or_gt_of_ne hik with hi | hi
  · have he : (i:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_iff.mpr hi)
    linarith [neg_le_abs ((i:ℝ)-k)]
  · have he : (k:ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_iff.mpr hi)
    linarith [le_abs_self ((i:ℝ)-k)]

private theorem pair_bound (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j) (h : GaussianMoments (rescale s A) V)
    (hK : IsCompact K) (hR : ∀ v ∈ K, ‖v‖ ≤ R) (hη : 0 < η)
    (ht : Real.exp (-V*t^2/2) * R^2 < η/2) :
    ∀ᶠ j in atTop, ∀ v ∈ K, ‖⟪v,U j (t/s j) v⟫_ℂ‖ ≤ η := by
  have hk := hK.image (f:=fun v => (t,v,v)) (by fun_prop)
  have he := (Metric.tendstoUniformlyOn_iff.mp (hu.gaussian_joint hJ ha hs h hk)) _ (half_pos hη)
  filter_upwards [he] with j hj v hv
  have hx := hj (t,v,v) ⟨v,hv,rfl⟩
  let z := (Real.exp (-V*t^2/2):ℂ) * ⟪v,v⟫_ℂ
  let w := phase (e j) (t/s j) * ⟪v,U j (t/s j) v⟫_ℂ
  have hz : ‖z‖ < η/2 := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) ht
    rw [sq]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hR v hv) (hR v hv) (norm_nonneg _) ((norm_nonneg _).trans (hR v hv)))
  have hw : ‖w‖ ≤ η := by
    have hx' : dist w z < η/2 := (dist_comm _ _).trans_lt hx
    have hg := dist_triangle w z 0
    rw [dist_zero_right,dist_zero_right] at hg
    linarith
  simpa only [w,norm_mul,phase_norm,one_mul] using hw

/-- The spacing depends on the compact set of tests and the prescribed
coherence. The number of translations is fixed before taking the limit. -/
theorem Generates.spaced (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j) (h : GaussianMoments (rescale s A) V)
    (hV : 0 < V) (hK : IsCompact K) (hR : ∀ v ∈ K, ‖v‖ ≤ R) (hη : 0 < η) (n : ℕ) :
    ∃ D > 0, ∀ᶠ j in atTop, ∀ i ∈ range n, ∀ k ∈ range n, i ≠ k → ∀ v ∈ K,
      ‖⟪U j (-((i:ℝ)*D/s j)) v,U j (-((k:ℝ)*D/s j)) v⟫_ℂ‖ ≤ η := by
  obtain ⟨D,hD,hD'⟩ := gaussian_delay hV R (half_pos hη)
  refine ⟨D,hD,?_⟩
  apply (eventually_all_finset _).mpr
  intro i _
  apply (eventually_all_finset _).mpr
  intro k _
  by_cases hik : i = k
  · exact Eventually.of_forall (fun _ hh => (hh hik).elim)
  have hp := pair_bound hu hJ ha hs h hK hR hη (hD' _ (discrete_spacing hik hD))
  filter_upwards [hp] with j hj _ v hv
  rw [(hu.law j).reverse_inner,←ContinuousLinearMap.mul_apply,←(hu.law j).add,
    show (i:ℝ)*D/s j + -(k*D/s j) = ((i:ℝ)-k)*D/s j by ring]
  exact hj v hv

#print axioms Generates.spaced
end ADM.SplitWick.Recovery
