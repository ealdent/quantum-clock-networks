import ModularTime.AreaIndex

/-! Reading from probabilities, including the worst competing shift,
and explicitly matched canonical Gaussian data below the threshold. -/
noncomputable section
namespace ModularTime.Gowdy.Dilation
open Real Set Filter Cov
open scoped Topology
set_option maxHeartbeats 850000

variable {p κ A B v w : ℝ} {z : ℕ → ℝ}

theorem distinguish (hp : 1 ≤ p)
    (hv : discrepancy p z (models κ v A)) (hw : discrepancy p z (models κ w B)) :
    A = B := by
  by_contra hn
  exact hp.not_gt ((linear_index hn κ v w p).2.mp (triangle hv hw))

/-- The actual probabilities may be different from the vacuum in every mode. -/
theorem known_momentum (hp : 1 ≤ p)
    (hv : discrepancy p z (models κ v (v/2))) (hw : discrepancy p z (models κ w (w/2))) :
    v = w := by linarith [distinguish hp hv hw]

theorem strictly_cubic (hv : 0 < v) (hw : 0 < w) (h : v ≠ w)
    (hk : 0 ≤ κ) (ha : 0 ≤ A) (hn : 0 < A ∨ 0 < κ) :
    cubic κ v A ≠ cubic κ w A := by
  have ht : 0 < A*(v+w)+κ*(v^2+v*w+w^2) := by rcases hn with h|h <;> positivity
  apply sub_ne_zero.mp
  rw [show cubic κ v A-cubic κ w A = (v-w)*(A*(v+w)+κ*(v^2+v*w+w^2))/8 by
    unfold cubic; ring]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h) ht.ne') (by norm_num)

theorem unknown_momentum (hp : 5 ≤ p) (hv : 0 < v) (hw : 0 < w)
    (hk : 0 ≤ κ) (ha : 0 ≤ A) (hn : 0 < A ∨ 0 < κ)
    (h₁ : discrepancy p z (models κ v A)) (h₂ : discrepancy p z (models κ w B)) :
    v = w ∧ A = B := by
  have he := distinguish (by linarith) h₁ h₂
  subst B
  refine ⟨?_,rfl⟩
  by_contra h
  exact hp.not_gt ((cubic_index (strictly_cubic hv hw h hk ha hn) p).2.mp (triangle h₁ h₂))

theorem match_shift (hv : 0 < v) (hw : v < w) (hw' : w ≤ 2*v) :
    ∃ t ∈ Icc (0:ℝ) (1/4), (1/2-t)*w = v/2 := by
  refine ⟨(w-v)/(2*w),⟨by have := sub_pos.mpr hw; have := hv.trans hw; positivity,?_⟩,?_⟩
  · rw [div_le_iff₀ (by linarith : 0 < 2*w)]
    linarith
  · have := hv.trans hw
    field_simp
    ring

theorem alias_cost (hv : 0 < v) (hw : v < w) (hw' : w ≤ 2*v)
    (hk : 0 ≤ κ) (p : ℝ) :
    ∃ t ∈ Icc (0:ℝ) (1/4), (1/2-t)*w = v/2 ∧
    (domain p (axis ∘ cross κ v (v/2)) (axis ∘ cross κ w ((1/2-t)*w)) ↔ p < 5) := by
  obtain ⟨t,ht,he⟩ := match_shift hv hw hw'
  refine ⟨t,ht,he,?_⟩
  rw [he]
  exact (cubic_index (strictly_cubic hv (hv.trans hw) hw.ne hk
    (by positivity : 0 ≤ v/2) (.inl (by positivity))) p).1

/-- At the canonical half shift the instantaneous reference carries no
correlation at all, whereas the derivative-retaining reference still does. -/
theorem half_shift (hv : 0 < v) (hw : 0 < w) (h : v ≠ w) (p : ℝ) :
    cross 0 v 0 = cross 0 w 0 ∧
    (domain p (axis ∘ cross 1 v 0) (axis ∘ cross 1 w 0) ↔ p < 5) := by
  constructor
  · funext i
    simp [cross,corr,coeff]
  · exact (cubic_index (strictly_cubic hv hw h zero_le_one le_rfl (.inr zero_lt_one)) p).1

/-- Explicit admissible identical data for two parameters whenever the
normalized gap is summable. Each input can be independently rescaled. -/
theorem realize_common {U W : Family} (hu : ∀ i, (U i).ground)
    (hw : ∀ i, (W i).ground) (hd : domain p (Cov.normalize ∘ U) (Cov.normalize ∘ W)) :
    ∃ V Z : Family, (∀ i, (V i).ground ∧ (Z i).ground) ∧
      domain p U V ∧ domain p W Z ∧
      ∀ i, ∃ r > 0, ∃ s > 0, Cov.scale r (V i) = Cov.scale s (Z i) := by
  choose r hr he using fun i => choose_scale (hu i)
  choose s hs hf using fun i => choose_scale (hw i)
  let V (i : ℕ) := Cov.scale (r i)⁻¹ (Cov.normalize (W i))
  have vg (i : ℕ) : (V i).ground := by
    have hi := hr i
    have ha : (Cov.normalize (W i)).ground := axis_ground _
    refine ⟨mul_pos (by positivity : 0 < (r i)⁻¹) ha.1,?_⟩
    rw [← ha.2]
    unfold V Cov.scale Cov.det
    dsimp only
    field_simp
  refine ⟨V,W,fun i => ⟨vg i,hw i⟩,?_,?_,?_⟩
  · unfold domain at hd ⊢
    convert hd using 1
    funext i
    dsimp only [Function.comp_apply]
    rw [← he]
    have hi := hr i
    unfold V Cov.scale loss form
    dsimp only
    field_simp
  · unfold domain budget loss
    simp_rw [Cov.self (hw _),sub_self,mul_zero]
    exact summable_zero
  · intro i
    refine ⟨r i,hr i,s i,hs i,?_⟩
    rw [hf]
    have hi := hr i
    unfold V Cov.scale
    dsimp only
    rw [show r i*((r i)⁻¹*(Cov.normalize (W i)).P) = (Cov.normalize (W i)).P by field_simp,
      show (Cov.normalize (W i)).Q/(r i)⁻¹/r i = (Cov.normalize (W i)).Q by field_simp]

end ModularTime.Gowdy.Dilation
