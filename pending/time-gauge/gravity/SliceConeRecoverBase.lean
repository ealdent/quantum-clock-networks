import SliceNormalBase

/-! # Recover the ambient form from its normal and the diagonal contravariant readings -/
noncomputable section
namespace ADM.Slice.Cone

variable {f g : Frame} {z : Jet}

theorem up_symm (hz : z ∈ f.dom) (l m : Cov) :
    l (f.up z m) = m (f.up z l) := by
  rw [← f.raise z hz l, f.sym z hz, f.raise z hz]

theorem up_eq (hz : z ∈ f.dom) (hz' : z ∈ g.dom)
    (h : ∀ l : Cov, l ≠ 0 → l (f.up z l) = l (g.up z l)) : f.up z = g.up z := by
  have he (l : Cov) : l (f.up z l) = l (g.up z l) := by
    by_cases hl : l = 0
    · simp [hl]
    · exact h l hl
  have hb (l m : Cov) : l (f.up z m) = l (g.up z m) := by
    have hs := he (l + m)
    simp only [map_add,ContinuousLinearMap.add_apply,up_symm hz m l,up_symm hz' m l] at hs
    linarith only [hs, he l, he m]
  apply ContinuousLinearMap.ext
  intro m
  funext i
  exact hb (ContinuousLinearMap.proj i) m

/-- The metric in a mixed normal, raised-covector and tangent basis. -/
theorem mixed (hz : z ∈ f.dom) (a b : ℝ) (l : Cov) (u : X) :
    f.g z.1 (a • f.n z + z.2 (f.up z l)) (b • f.n z + z.2 u) =
      -(a*b) + l u := by
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    f.unit z hz,f.orth z hz,f.raise z hz]
  rw [f.sym z hz (z.2 _) (f.n z),f.orth z hz]
  simp [mul_comm]

/-- No horizontality or sign convention is required when the chosen normals agree. -/
theorem recover_normal (hz : z ∈ f.dom) (hz' : z ∈ g.dom) (hn : f.n z = g.n z)
    (h : ∀ l : Cov, l ≠ 0 → l (f.up z l) = l (g.up z l)) : f.g z.1 = g.g z.1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨a,l,hv⟩ : ∃ a : ℝ, ∃ l : Cov, v = a • f.n z + z.2 (f.up z l) :=
    ⟨_,_,f.split_formula hz v⟩
  obtain ⟨b,u,hw⟩ := f.split hz w
  rw [hv,hw,mixed hz,hn,up_eq hz hz' h,mixed hz']

theorem recover {r : ℝ} (hz : z ∈ f.dom) (hz' : z ∈ g.dom)
    (hf : f.n z = (r,0)) (hg : g.n z = (r,0))
    (h : ∀ l : Cov, l ≠ 0 → l (f.up z l) = l (g.up z l)) : f.g z.1 = g.g z.1 :=
  recover_normal hz hz' (hf.trans hg.symm) h

#print axioms up_eq
#print axioms mixed
#print axioms recover_normal
#print axioms recover

end ADM.Slice.Cone
