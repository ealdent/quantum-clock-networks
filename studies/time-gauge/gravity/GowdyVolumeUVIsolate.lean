import GowdyVolumeUVIsolateBase

/-! # A moving excitation in the full radiation product

The implementing unitary intertwines every local operator. Pulling
the output excitation through the implementer reduces the norm error
exactly to a single oscillator. Admissibility then controls the vacuum
part of that error.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

theorem vacuum_site_norm (A B : Product.Op Oscillator) (n : ℕ) (z : ℂ) :
    ‖Product.site ground n A Ω - z • Product.site ground n B Ω‖ =
      ‖A (ket 0) - z • B (ket 0)‖ := by
  have he : Product.slot (Product.reference ground) n ground.val = Ω :=
    Product.slot_self (Product.reference ground) n
  have hf : Product.fill (Product.reference ground) n ground.val = Product.reference ground :=
    Product.fill_self (Product.reference ground) n
  rw [← he, Product.site_slot, Product.site_slot, ← map_smul, ← map_sub,
    Product.slot_apply, Product.norm_fill, hf, Product.reference_norm, one_mul]
  rfl

/-- Exact one-site expression for the error on the full vacuum. -/
theorem excite_error (k a b : ℝ) (n : ℕ) (z : ℂ) :
    ‖tower k a b (excite n Ω) - z • excite n (tower k a b Ω)‖ =
      ‖dressed k a b n (ket 1) - z • R (dressed k a b n (ket 0))‖ := by
  let D := dressed k a b n
  let B := (D.trans R).trans D.symm
  have he (x : Oscillator) : D (B x) = R (D x) := by
    unfold B
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  have ht : tower k a b (Product.site ground n B Ω) = excite n (tower k a b Ω) :=
    VolumeUVProduct.implement_implements ground (dressed k a b) (admissible k a b) n B R he Ω
  rw [← ht, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map, excite, vacuum_site_norm]
  rw [← D.norm_map (R (ket 0) - z • B (ket 0)), map_sub, map_smul, he, R_zero]

theorem dressed_ground (k a b : ℝ) :
    Tendsto (fun n => ‖dressed k a b n (ket 0) - ket 0‖) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ⟪ket 0,dressed k a b n (ket 0)⟫_ℂ) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (admissible k a b).tendsto_atTop_zero
  have hh : Tendsto (fun n => (⟪ket 0,dressed k a b n (ket 0)⟫_ℂ).re) atTop (𝓝 1) :=
    (Complex.continuous_re.tendsto _).comp h
  have he := ((tendsto_const_nhds (x := (2:ℝ))).sub (hh.const_mul 2)).sqrt
  rw [mul_one, sub_self, Real.sqrt_zero] at he
  refine he.congr fun n => ?_
  rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ),
    LinearIsometryEquiv.norm_map, ket_norm, RCLike.re_to_complex]
  congr 1
  ring

theorem excite_bound (k a b : ℝ) (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖tower k a b (excite n Ω) - z • excite n (tower k a b Ω)‖ ≤
      ‖dressed k a b n (ket 1) - z • ket 1‖ + ‖dressed k a b n (ket 0) - ket 0‖ := by
  rw [excite_error]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z • ket 1) _).trans ?_
  refine add_le_add le_rfl ?_
  rw [← smul_sub, norm_smul, hz, one_mul, ← R_zero, ← map_sub,
    LinearIsometryEquiv.norm_map, norm_sub_rev]

theorem excite_tendsto (k a b : ℝ) (L : ℕ → ℂ)
    (hL : ∀ n, ‖L n‖ = 1)
    (h : Tendsto (fun n => ‖dressed k a b n (ket 1) - L n • ket 1‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖tower k a b (excite n Ω) - L n • excite n (tower k a b Ω)‖)
      atTop (𝓝 0) := by
  have he := h.add (dressed_ground k a b)
  rw [add_zero] at he
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => excite_bound k a b n (hL n)) he

#print axioms vacuum_site_norm
#print axioms excite_error
#print axioms dressed_ground
#print axioms excite_bound
#print axioms excite_tendsto

end ADM.Gowdy.VolumeUV
