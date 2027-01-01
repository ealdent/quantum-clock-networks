import GowdyProductSlot

/-! # Weak limits of observables on a receding site

A finite pair of words tests a sufficiently distant entry only in
the reference vector. Uniform boundedness then extends the limiting
matrix coefficient to the completed product.
-/
noncomputable section
namespace ADM.Gowdy.Product
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 220000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem tail_entry_value (h : Vacuum H) (A : ℕ → Space h →L[ℂ] Space h)
    (v w : ℕ → H)
    (he : ∀ n f, A n (ket f) = ⟪w n,f.val n⟫_ℂ • slot f n (v n)) (f g : Word h) :
    ∀ᶠ n in atTop, ⟪ket f,A n (ket g)⟫_ℂ =
      (⟪w n,h.val⟫_ℂ * ⟪h.val,v n⟫_ℂ) * ⟪ket f,ket g⟫_ℂ := by
  filter_upwards [eventually_ge_atTop (level f),eventually_ge_atTop (level g)] with n hf hg
  have hf' : fill f n h.val = f := (after_level f n hf) ▸ fill_self f n
  have hg' : fill g n h.val = g := (after_level g n hg) ▸ fill_self g n
  rw [he,inner_smul_right,slot_apply,inner_fill_right,hf',hg',after_level f n hf,after_level g n hg]
  ring

private theorem finite_entry (h : Vacuum H) (A : ℕ → Space h →L[ℂ] Space h)
    {z : ℕ → ℂ} (he : ∀ f g : Word h, ∀ᶠ n in atTop, ⟪ket f,A n (ket g)⟫_ℂ =
      z n * ⟪ket f,ket g⟫_ℂ) (a b : Formal h) :
    ∀ᶠ n in atTop, ⟪embed h a,A n (embed h b)⟫_ℂ =
      z n * ⟪embed h a,embed h b⟫_ℂ := by
  have ht : ∀ᶠ n in atTop, ∀ i ∈ a.support, ∀ j ∈ b.support,
      ⟪ket i,A n (ket j)⟫_ℂ = z n * ⟪ket i,ket j⟫_ℂ :=
    (eventually_all_finset a.support).mpr fun i _ =>
      (eventually_all_finset b.support).mpr fun j _ => he i j
  filter_upwards [ht] with n hn
  simp only [embed_sum,map_sum,map_smul,sum_inner,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,hn i hi j hj]
  ring

theorem tail_site_limit (h : Vacuum H) (A : ℕ → Space h →L[ℂ] Space h)
    {C : ℝ} (hm : ∀ n x, ‖A n x‖ ≤ C*‖x‖) {z : ℕ → ℂ} {v : ℂ}
    (hz : Tendsto z atTop (𝓝 v))
    (he : ∀ f g : Word h, ∀ᶠ n in atTop, ⟪ket f,A n (ket g)⟫_ℂ = z n * ⟪ket f,ket g⟫_ℂ)
    (x y : Space h) : Tendsto (fun n => ⟪x,A n y⟫_ℂ) atTop (𝓝 (v*⟪x,y⟫_ℂ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let loss (p : Space h × Space h) :=
    ‖x-p.1‖ * (C*‖y‖) + ‖p.1‖ * (C*‖y-p.2‖) +
      dist (v*⟪p.1,p.2⟫_ℂ) (v*⟪x,y⟫_ℂ)
  have hc : Continuous loss := by unfold loss; fun_prop
  have h₀ : loss (x,y) < ε/2 := by simpa [loss] using half_pos hε
  obtain ⟨⟨a,b⟩,ha⟩ := ((embed_dense h).prodMap (embed_dense h)).mem_nhds
    ((hc.tendsto (x,y)).eventually_lt_const h₀)
  change loss (embed h a,embed h b) < ε/2 at ha
  have ht : Tendsto (fun n => ⟪embed h a,A n (embed h b)⟫_ℂ) atTop
      (𝓝 (v*⟪embed h a,embed h b⟫_ℂ)) :=
    (hz.mul_const _).congr' ((finite_entry h A he a b).mono fun _ hn => hn.symm)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with n hn
  have hi : dist ⟪x,A n y⟫_ℂ ⟪embed h a,A n (embed h b)⟫_ℂ ≤
      ‖x-embed h a‖ * (C*‖y‖) + ‖embed h a‖ * (C*‖y-embed h b‖) := by
    refine (dist_triangle _ ⟪embed h a,A n y⟫_ℂ _).trans ?_
    rw [dist_eq_norm,dist_eq_norm,← inner_sub_left,← inner_sub_right,← map_sub]
    exact add_le_add ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hm n y) (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hm n _) (norm_nonneg _)))
  refine (dist_triangle4 _ ⟪embed h a,A n (embed h b)⟫_ℂ (v*⟪embed h a,embed h b⟫_ℂ) _).trans_lt ?_
  unfold loss at ha
  linarith only [hi,hn,ha]

#print axioms tail_entry_value
#print axioms tail_site_limit

end ADM.Gowdy.Product
