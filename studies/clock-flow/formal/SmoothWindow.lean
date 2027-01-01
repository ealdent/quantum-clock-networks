import ClockFlow.IntervalMean

/-! Strong accuracy on two compact time orbits gives graph-norm
accuracy for a common averaging window. -/
noncomputable section
namespace ClockFlow.Control
open Complex Filter Topology Set MeasureTheory InnerProductSpace
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {K B R S : G →ₗ[ℂ] G} {r s t ε δ : ℝ} {x y : G}
variable {g : Graph G E} {U : ℝ → E ≃ₗᵢ[ℂ] E} {W Y : E → E}

def orbit (U : ℝ → E ≃ₗᵢ[ℂ] E) (W : E → E) (z : E) (s : ℝ) :=
  U s (W (U (-s) z))

structure Average (g : Graph G E) (U : ℝ → E ≃ₗᵢ[ℂ] E) (W : E → E)
    (t : ℝ) (K : G →ₗ[ℂ] G) : Prop where
  cont : ∀ z, Continuous (orbit U W z)
  put : ∀ x, g.put (K x)=mean t (orbit U W (g.put x))
  change : ∀ x, HasDerivAt (fun s => ∫ u in s..s+t, orbit U W (g.put x) u)
    (t • (g.rate (K x)-mean t (orbit U W (g.rate x)))) 0

theorem orbit_dist (U : ℝ → E ≃ₗᵢ[ℂ] E) (W Y : E → E) (z : E) (s : ℝ) :
    ‖orbit U W z s-orbit U Y z s‖ = dist (W (U (-s) z)) (Y (U (-s) z)) := by
  rw [orbit,orbit,← map_sub,LinearIsometryEquiv.norm_map,dist_eq_norm]

variable [CompleteSpace E]

theorem Average.rate (a : Average g U W t K) (h : 0 < t) (x : G) :
    g.rate (K x) = t⁻¹ • (orbit U W (g.put x) t-orbit U W (g.put x) 0)
      + mean t (orbit U W (g.rate x)) := by
  have j := (a.change x).unique (edge_rate (a.cont _) t)
  rw [← j,inv_smul_smul₀ h.ne',sub_add_cancel]

def compact (U : ℝ → E ≃ₗᵢ[ℂ] E) (t : ℝ) (P : Set E) :=
  (fun y : ℝ × E => U (-y.1) y.2) '' (Icc (0:ℝ) t ×ˢ P)

def guard (g : Graph G E) (U : ℝ → E ≃ₗᵢ[ℂ] E) (t : ℝ) (F : Set G) :=
  compact U t ((g.put '' F) ∪ (g.rate '' F))

omit [CompleteSpace E] in
theorem finite_orbit (c : Continuous (fun y : ℝ × E => U (-y.1) y.2)) {F : Set G}
    (j : F.Finite) : IsCompact (guard g U t F) :=
  (isCompact_Icc.prod ((j.image g.put).union (j.image g.rate)).isCompact).image c

theorem agreement (a : Average g U W t K) (b : Average g U Y t B) (h : 0 < t)
    {F : Set G} (p : x ∈ F) (k : ∀ z ∈ guard g U t F, dist (W z) (Y z) ≤ ε) :
    ‖K x-B x‖ ≤ (2+2/t)*ε := by
  have u (s : ℝ) (v : s ∈ Icc (0:ℝ) t) :
      ‖orbit U W (g.put x) s-orbit U Y (g.put x) s‖ ≤ ε := by
    rw [orbit_dist]
    exact k _ ⟨(s,g.put x),⟨v,Or.inl ⟨x,p,rfl⟩⟩,rfl⟩
  have z (s : ℝ) (v : s ∈ Icc (0:ℝ) t) :
      ‖orbit U W (g.rate x) s-orbit U Y (g.rate x) s‖ ≤ ε := by
    rw [orbit_dist]
    exact k _ ⟨(s,g.rate x),⟨v,Or.inr ⟨x,p,rfl⟩⟩,rfl⟩
  rw [g.size,map_sub,map_sub,a.put,b.put,a.rate h,b.rate h,add_sub_add_comm]
  apply (add_le_add (near_mean h (a.cont _) (b.cont _) u) (norm_add_le _ _)).trans
  apply (add_le_add le_rfl (add_le_add (near_edge h u)
    (near_mean h (a.cont _) (b.cont _) z))).trans_eq
  ring

end ClockFlow.Control
