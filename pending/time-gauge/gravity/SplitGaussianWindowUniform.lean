import SplitGaussianWindowSpacing
import SplitGaussianWindowIntegral

/-! # Uniform collapse of transition probabilities on long windows -/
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


/-- The start time and input vector are unrestricted. Even the measured vector
can vary over any compact subset of the ambient space. -/
theorem Generates.window_uniform (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j) (h : GaussianMoments (rescale s A) V)
    (hV : 0 < V) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∀ᶠ j in atTop, ∀ a b : ℝ, L ≤ (b-a)*s j →
      ∀ v ∈ K, ∀ y : H, window (U j) v y a b ≤ ε * ‖y‖^2 := by
  obtain ⟨M,hM⟩ := (hK.image continuous_norm).bddAbove
  let R := max M 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb : ∀ v ∈ K, ‖v‖ ≤ R := fun v hv => (hM ⟨v,hv,rfl⟩).trans (le_max_left _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(R^2+1)/ε)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  have hn₀ : 0 < n := by exact_mod_cast hn'
  let η := 1/(n:ℝ)^2
  have hη : 0 < η := by unfold η; positivity
  have he : 2*(R^2+(n:ℝ)^2*η)/n ≤ ε := by
    rw [show (n:ℝ)^2*η = 1 by unfold η; field_simp]
    exact ((div_le_iff₀ hn').mpr (by linarith only [(div_lt_iff₀ hε).mp hn]))
  obtain ⟨D,hD,hd⟩ := hu.spaced hJ ha hs h hV hK hb hη n
  refine ⟨n*D,by positivity,?_⟩
  filter_upwards [hd] with j hj a b hab v hv y
  have hsj := hs j
  have ha' : a < b := sub_pos.mp (pos_of_mul_pos_left (lt_of_lt_of_le
    (show 0 < n*D by positivity) hab) hsj.le)
  refine (window_bessel (hu.law j) hR (hb v hv) hη.le hn₀ (d:=fun i => i*D/s j) ha'
    ?_ (fun i hi k hk hik => hj i hi k hk hik v hv) y).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  intro i hi
  refine ⟨by positivity,(div_le_iff₀ hsj).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) hD.le).trans hab

variable {a b : ℕ → ℝ} {w y : ℕ → H} {C : ℝ}

theorem Generates.window_compact (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j) (h : GaussianMoments (rescale s A) V)
    (hV : 0 < V) (hK : IsCompact K) (hw : ∀ j, w j ∈ K)
    (hy : ∀ j, ‖y j‖ ≤ C) (hl : Tendsto (fun j => (b j-a j)*s j) atTop atTop) :
    Tendsto (fun j => window (U j) (w j) (y j) (a j) (b j)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L,hL,hu'⟩ := hu.window_uniform hJ ha hs h hV hK
    (show 0 < ε/(C^2+1) by positivity)
  filter_upwards [hu',hl.eventually (eventually_ge_atTop L)] with j hj hj'
  have hab := sub_pos.mp (pos_of_mul_pos_left (hL.trans_le hj') (hs j).le)
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (window_nonneg _ _ _ hab.le)]
  refine (hj _ _ hj' _ (hw j) _).trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left
    ((pow_le_pow_left₀ (norm_nonneg _) (hy j) 2).trans_lt (lt_add_one _)) hε

theorem Generates.window_collapse (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j) (h : GaussianMoments (rescale s A) V)
    (hV : 0 < V) (v : H) (hy : ∀ j, ‖y j‖ ≤ C)
    (hl : Tendsto (fun j => (b j-a j)*s j) atTop atTop) :
    Tendsto (fun j => window (U j) v (y j) (a j) (b j)) atTop (𝓝 0) :=
  hu.window_compact hJ ha hs h hV (isCompact_singleton (x:=v)) (fun _ => rfl) hy hl

#print axioms Generates.window_uniform
#print axioms Generates.window_compact
#print axioms Generates.window_collapse
end ADM.SplitWick.Recovery
