import ClockFlow.KaplanskyWindow

/-! On the energy-limited ideal gate the averaging window can be
removed after approximation. There is no uniform error requirement
on the global unit ball. -/
noncomputable section
namespace ClockFlow.Control
open Complex Filter Topology Set MeasureTheory InnerProductSpace
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {K B R S : G →ₗ[ℂ] G} {r s t ε δ : ℝ} {x y : G}
variable {g : Graph G E} {U : ℝ → E ≃ₗᵢ[ℂ] E} {W Y : E → E}

variable [CompleteSpace E] {f : ℝ → E}

theorem shrink (p : Continuous f) :
    Tendsto (fun t => mean t f) (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨δ,d,a⟩ := Metric.continuousAt_iff.mp (p.continuousAt (x := 0)) _ (half_pos e)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds d)]
    with t (h : 0 < t) (m : t < δ)
  have i : mean t (fun _ => f 0) = f 0 := by
    rw [mean,intervalIntegral.integral_const,sub_zero,inv_smul_smul₀ h.ne']
  rw [dist_eq_norm]
  have w := near_mean h p (continuous_const (y := f 0)) (ε := ε/2) (by
    intro z hz
    rw [← dist_eq_norm]
    apply (a (x := z) _).le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
    exact hz.2.trans_lt m)
  rw [i] at w
  exact w.trans_lt (half_lt_self e)

variable {A : ℝ → G →ₗ[ℂ] G}

theorem graph_shrink (m : ∀ t > 0, Average g U W t (A t))
    (start : ∀ z, orbit U W z 0 = W z) (fwd : ∀ x, W (g.put x) = g.put (K x))
    (d : ∀ x, HasDerivAt (orbit U W (g.put x)) (g.rate (K x)-W (g.rate x)) 0)
    (x : G) : Tendsto (fun t => A t x) (𝓝[>] (0:ℝ)) (𝓝 (K x)) := by
  have p := shrink ((m 1 one_pos).cont (g.put x))
  rw [start,fwd] at p
  have j := (d x).tendsto_slope_zero_right.add (shrink ((m 1 one_pos).cont (g.rate x)))
  rw [start (g.rate x),sub_add_cancel] at j
  have u := (p.sub_const (g.put (K x))).norm.add (j.sub_const (g.rate (K x))).norm
  simp only [sub_self,norm_zero,add_zero] at u
  rw [tendsto_iff_dist_tendsto_zero]
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t)
  simp only [dist_eq_norm,g.size,map_sub,(m t h).put,(m t h).rate h,zero_add]

omit [CompleteSpace E] in
theorem via_windows {T : Set (G → G)} {V : ℝ → G →ₗ[ℂ] G}
    (p : CayleyData g K R r)
    (a : ∀ t > 0, Nonempty (CayleyData g (A t) (V t) s))
    (y : ∀ t > 0, Approx T (step (V t)))
    (h : ∀ x : G, Tendsto (fun t => A t x) (𝓝[>] (0:ℝ)) (𝓝 (K x))) :
    Approx T (step R) := by
  let C : Set (G → G) := {f | ∃ t > 0, f=step (V t)}
  apply trans (T := C) _ (by rintro _ ⟨t,j,rfl⟩; exact y t j)
  obtain ⟨j⟩ := a _ one_pos
  apply gate (s := s) p j.bound
  intro F f ε e
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ F, dist (A t x) (K x)<ε :=
    f.eventually_all.mpr (fun x _ => Metric.tendsto_nhds.mp (h x) _ e)
  obtain ⟨t,u,v⟩ := (w.and eventually_mem_nhdsWithin).exists
  exact ⟨_,⟨A t,V t,rfl,a t v,t,v,rfl⟩,u⟩

end ClockFlow.Control
