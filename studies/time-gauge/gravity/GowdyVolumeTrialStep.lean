import GowdyVolumeTrialProduct

/-! # Centered differences of the product wave

A pointwise bound by three translates costs at most three times the
original Hilbert norm. Each translation acts on a single field at a
single site, so no factor grows with the size of configuration space. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrial
open VolumeGraph VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {m N : ℕ} [NeZero N] {δ η : ℝ}

def Controlled (δ η t : ℝ) (u d : ZMod m × ZMod m) : Prop :=
  ∀ v, |profile δ η (v+u) - profile δ η (v-u)| ≤
    2*t*(profile δ η v + profile δ η (v+d) + profile δ η (v-d))

theorem Controlled.at_site {t : ℝ} {u d : ZMod m × ZMod m} (h : Controlled δ η t u d)
    (i : ZMod N) (c : Config N m) :
    |amplitude δ η (c + kick i u) - amplitude δ η (c - kick i u)| ≤
      2*t*(amplitude δ η c + amplitude δ η (c + kick i d) +
        amplitude δ η (c - kick i d)) := by
  rw [amplitude_add,amplitude_sub,amplitude_at δ η c i,amplitude_add,amplitude_sub,
    ← sub_mul,abs_mul,abs_of_nonneg (rest_nonneg δ η c i),← add_mul,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h (c i)) (rest_nonneg _ _ _ _)

variable [NeZero m]

theorem controlled_q (hδ : 0 < δ) (η : ℝ) :
    ∃ d : ZMod m × ZMod m, Controlled δ η δ (1,0) d := by
  obtain ⟨d,hd⟩ := tent_difference (m := m) hδ
  refine ⟨(d,0),fun v => ?_⟩
  simp only [profile,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero]
  rw [← sub_mul,abs_mul,abs_of_nonneg (tent_nonneg η v.2),← add_mul,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd v.1) (tent_nonneg _ _)

theorem controlled_psi (δ : ℝ) (hη : 0 < η) :
    ∃ d : ZMod m × ZMod m, Controlled δ η η (0,1) d := by
  obtain ⟨d,hd⟩ := tent_difference (m := m) hη
  refine ⟨(0,d),fun v => ?_⟩
  simp only [profile,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero]
  rw [← mul_sub,abs_mul,abs_of_nonneg (tent_nonneg δ v.1),← mul_add,← mul_add,
    mul_left_comm (2*η)]
  exact mul_le_mul_of_nonneg_left (hd v.2) (tent_nonneg _ _)

theorem norm_bound {ι : Type} [Fintype ι] {x y : Wave ι} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ c, ‖x c‖ ≤ C * ‖y c‖) : ‖x‖ ≤ C * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  exact Finset.sum_le_sum (fun c _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h c) _)

def triple (i : ZMod N) (d : ZMod m × ZMod m) (x : Space N m) : Space N m :=
  x + pull (shiftAt i d) x + (pull (shiftAt i d)).symm x

theorem triple_norm (i : ZMod N) (d : ZMod m × ZMod m) (x : Space N m) :
    ‖triple i d x‖ ≤ 3 * ‖x‖ := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact le_of_eq (by ring)

theorem triple_apply (i : ZMod N) (d : ZMod m × ZMod m) (x : Space N m) (c : Config N m) :
    triple i d x c = x c + x (c + kick i d) + x (c - kick i d) := by
  change x c + pull (shiftAt i d) x c + (pull (shiftAt i d)).symm x c = _
  rw [pull_symm_apply]
  rfl

theorem triple_abs (δ η : ℝ) (i : ZMod N) (d : ZMod m × ZMod m) (c : Config N m) :
    ‖triple i d (product N m δ η) c‖ =
      amplitude δ η c + amplitude δ η (c + kick i d) + amplitude δ η (c - kick i d) := by
  rw [triple_apply,product_apply,product_apply,product_apply,
    ← Complex.ofReal_add,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (add_nonneg (add_nonneg (amplitude_nonneg _ _ _)
    (amplitude_nonneg _ _ _)) (amplitude_nonneg _ _ _))

theorem Controlled.center {t : ℝ} {u d : ZMod m × ZMod m} (h : Controlled δ η t u d)
    (ht : 0 < t) (i : ZMod N) :
    ‖pull (shiftAt i u) (product N m δ η) - (pull (shiftAt i u)).symm (product N m δ η)‖ ≤
      6*t*‖product N m δ η‖ := by
  refine le_trans (b := 2*t*‖triple i d (product N m δ η)‖) ?_ ?_
  · apply norm_bound (by positivity)
    intro c
    rw [PiLp.sub_apply,pull_apply,pull_symm_apply,product_apply,product_apply,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,triple_abs]
    exact h.at_site i c
  · exact (mul_le_mul_of_nonneg_left (triple_norm i d _) (by positivity)).trans_eq (by ring)

#print axioms Controlled
#print axioms Controlled.at_site
#print axioms controlled_q
#print axioms controlled_psi
#print axioms norm_bound
#print axioms triple
#print axioms triple_norm
#print axioms triple_apply
#print axioms triple_abs
#print axioms Controlled.center

end ADM.Gowdy.VolumeTrial
