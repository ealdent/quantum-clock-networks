import ClockFlow.Bend

/-! Strip uniqueness from a single half-ray of zero boundary values. -/
noncomputable section
namespace ClockFlow.Edge
open Complex Filter Topology Set MeasureTheory
variable {f : ℂ → ℂ} {c h : ℝ} {z w : ℂ}

theorem band_open (h : ℝ) : IsOpen (band h) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

theorem side_open (c h : ℝ) : IsOpen (side c h) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_im continuous_const)

theorem side_connected (c h : ℝ) : IsPreconnected (side c h) :=
  ((convex_halfSpace_gt reLm.isLinear c).inter (convex_halfSpace_lt imLm.isLinear h)).isPreconnected

theorem band_connected (h : ℝ) : IsPreconnected (band h) :=
  ((convex_halfSpace_gt imLm.isLinear 0).inter (convex_halfSpace_lt imLm.isLinear h)).isPreconnected

theorem Boundary.flat (a : Boundary c h f) (hh : 0 < h) : EqOn (prim f) 0 (side c h) := by
  have t : DifferentiableOn ℂ (prim f) (side c h) :=
    fun z p => (a.derivative p).differentiableAt.differentiableWithinAt
  let w : ℂ := ↑(c+1)-I
  have s : w ∈ side c h := ⟨by simp [w],by simp [w]; linarith⟩
  apply (t.analyticOnNhd (side_open c h)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (side_connected _ _) s
  have k : w.im < 0 := by simp [w]
  filter_upwards [(side_open c h).mem_nhds s,isOpen_lt continuous_im continuous_const |>.mem_nhds k]
    with z hz l
  exact a.below hz.1 l.le

theorem Boundary.interior (a : Boundary c h f) (hh : 0 < h) : EqOn f 0 (band h) := by
  let w : ℂ := ↑(c+1)+↑(h/2)*I
  have s : w ∈ band h := ⟨by simp [w,hh],by simp [w,hh]⟩
  have r : w ∈ side c h := ⟨by simp [w],s.2⟩
  apply (a.diff.analyticOnNhd (band_open h)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (band_connected _) s
  filter_upwards [(side_open _ _).mem_nhds r] with z hz
  have g : prim f =ᶠ[𝓝 z] (fun _ => 0) :=
    (side_open _ _).eventually_mem hz |>.mono fun _ hx => a.flat hh hx
  exact (a.derivative hz).unique ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq g)

theorem Boundary.bottom (a : Boundary c h f) (hh : 0 < h) (x : ℝ) : f x = 0 := by
  have k : (x:ℂ) ∈ closure (band h) := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨y,p,q⟩ := exists_between (lt_min hh he)
    refine ⟨x+y*I, ⟨by simpa using p,by simpa using (lt_min_iff.mp q).1⟩,?_⟩
    rw [dist_eq_norm,← sub_sub,sub_self,zero_sub,norm_neg,norm_mul,norm_I,mul_one,norm_real,
      Real.norm_eq_abs,abs_of_pos p]
    exact (lt_min_iff.mp q).2
  exact (a.interior hh).closure a.cont continuous_const k

end ClockFlow.Edge
