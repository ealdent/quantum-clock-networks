import GowdyVolumeUVTailWeak

/-! # Weak limits along arbitrary escaping site indices

The site sequence may repeat or return to earlier indices. It suffices
that it eventually leaves each fixed initial segment.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVDirect
open History (Kin)
open Product (Op Space Vacuum)
open Filter MeasureTheory
open scoped InnerProductSpace Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem tail_site_weak_seq (h : Vacuum H) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (V : ℕ → Op H) {z : ℂ}
    (hz : Tendsto (fun n => ⟪h.val,V n h.val⟫_ℂ) atTop (𝓝 z)) (x y : Space h) :
    Tendsto (fun n => ⟪x,Product.site h (m n) (V n) y⟫_ℂ) atTop (𝓝 (z * ⟪x,y⟫_ℂ)) := by
  refine Product.tail_site_limit h
    (fun n => (Product.site h (m n) (V n)).toLinearIsometry.toContinuousLinearMap)
    (C := 1) ?_ hz ?_ x y
  · intro n u
    change ‖Product.site h (m n) (V n) u‖ ≤ 1 * ‖u‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
  · intro f g
    filter_upwards [hm.eventually (eventually_ge_atTop (Product.level f)),
      hm.eventually (eventually_ge_atTop (Product.level g))]
      with n hf hg
    have hf' : Product.fill f (m n) h.val = f := Product.after_level f (m n) hf ▸ Product.fill_self f (m n)
    have hg' : Product.fill g (m n) h.val = g := Product.after_level g (m n) hg ▸ Product.fill_self g (m n)
    change ⟪Product.ket f,Product.site h (m n) (V n) (Product.ket g)⟫_ℂ =
      ⟪h.val,V n h.val⟫_ℂ * ⟪Product.ket f,Product.ket g⟫_ℂ
    have he := Product.site_slot g (m n) (V n) (g.val (m n))
    rw [Product.slot_self] at he
    rw [he, Product.slot_apply, Product.inner_fill_right, hf', hg', Product.after_level f (m n) hf,
      Product.after_level g (m n) hg, mul_comm]

theorem tail_weak_seq (h : Vacuum H) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (U : ℕ → Op (Kin (Space h))) (V : ℕ → ℝ → Op H)
    (hu : ∀ n x, ∀ᵐ k : ℝ, U n x k = Product.site h (m n) (V n k) (x k))
    (z : ℝ → ℂ) (hz : ∀ k : ℝ, k ≠ 0 →
      Tendsto (fun n => ⟪h.val,V n k h.val⟫_ℂ) atTop (𝓝 (z k)))
    (x y : Kin (Space h)) :
    Tendsto (fun n => ⟪x,U n y⟫_ℂ) atTop (𝓝 (∫ k : ℝ, z k * ⟪x k,y k⟫_ℂ)) := by
  have hb : Integrable (fun k => ‖x k‖ * ‖y k‖) (volume : Measure ℝ) :=
    (Lp.memLp x).norm.integrable_mul (Lp.memLp y).norm
  simp_rw [L2.inner_def]
  refine tendsto_integral_of_dominated_convergence (fun k => ‖x k‖ * ‖y k‖)
    (fun n => (L2.integrable_inner (𝕜 := ℂ) x (U n y)).1) hb ?_ ?_
  · intro n
    filter_upwards [hu n y] with k hk
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hk, LinearIsometryEquiv.norm_map]
  · have hn : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
    have hall : ∀ᵐ k : ℝ, ∀ n, U n y k = Product.site h (m n) (V n k) (y k) :=
      ae_all_iff.mpr fun n => hu n y
    filter_upwards [hn, hall] with k hk he
    simp_rw [he]
    exact tail_site_weak_seq h m hm (fun n => V n k) (hz k hk) (x k) (y k)

#print axioms tail_site_weak_seq
#print axioms tail_weak_seq

end ADM.Gowdy.VolumeUVDirect
