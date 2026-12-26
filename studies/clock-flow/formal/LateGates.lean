import ClockFlow.IdealWindow

/-! Two applications of a locally approximable Cayley transform suffice
for all finite changes of the ideal register. The order of choosing
approximations matters for graph norms. -/
noncomputable section
namespace ClockFlow.Control
open Complex Filter Topology Set MeasureTheory InnerProductSpace
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {K B R S : G →ₗ[ℂ] G} {r s t ε δ : ℝ} {x y : G}
variable {g : Graph G E} {U : ℝ → E ≃ₗᵢ[ℂ] E} {W Y : E → E}

variable {T : Set (G → G)} {C : Set (E → E)}

theorem realize [CompleteSpace E]
    (c : Continuous (fun y : ℝ × E => U (-y.1) y.2))
    (start : ∀ z, orbit U W z 0 = W z)
    (u : Short W) (v : ∀ k ∈ C, Short k) (a : Approx C W)
    (avail : ∀ t > 0, ∀ Y ∈ C, ∃ B : G →ₗ[ℂ] G, Average g U Y t B ∧
      (B : G → G) ∈ Local g T (2/t))
    (p : CayleyData g K R r)
    (fwd : ∀ x, W (g.put x) = g.put (K x))
    (d : ∀ x, HasDerivAt (orbit U W (g.put x)) (g.rate (K x)-W (g.rate x)) 0)
    (win : ∀ t > 0, ∃ A V : G →ₗ[ℂ] G, Average g U W t A ∧
      Nonempty (CayleyData g A V s)) :
    Approx T (step R) := by
  choose! A V w z using win
  exact via_windows p z
    (fun t h => window c u v a (avail t h) (w t h) (z t h).some h)
    (graph_shrink w start fwd d)

omit [NormedSpace ℂ G] in
theorem product {f k : G → G}
    (cont : ∀ j ∈ T, Continuous j) (mul : ∀ i ∈ T, ∀ j ∈ T, i ∘ j ∈ T)
    (p : Approx T f) (q : Approx T k) : Approx T (f ∘ k) := by
  let S : Set (G → G) := {w | ∃ i ∈ T, w=i ∘ k}
  apply trans (T := S)
  · intro F h ε e
    obtain ⟨i,r,u⟩ := p _ (h.image k) _ e
    exact ⟨i ∘ k,⟨i,r,rfl⟩,fun x hx => u _ ⟨x,hx,rfl⟩⟩
  rintro _ ⟨i,r,rfl⟩ F h ε e
  have n : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x ∈ F,
      ∀ y, dist y (k x) < δ → dist (i y) (i (k x)) < ε := by
    rw [h.eventually_all]
    intro x _
    obtain ⟨a,b,j⟩ := Metric.continuousAt_iff.mp (cont i r |>.continuousAt (x := k x)) _ e
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds b)] with δ (m : δ < a)
    exact fun _ l => j (l.trans m)
  obtain ⟨δ,u,v⟩ := (n.and eventually_mem_nhdsWithin).exists
  obtain ⟨j,l,w⟩ := q F h _ v
  exact ⟨_,mul i r j l,fun x hx => u x hx _ (w x hx)⟩

end ClockFlow.Control
