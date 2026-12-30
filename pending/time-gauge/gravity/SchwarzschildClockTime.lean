import SchwarzschildClockReadings
import Horizon

/-!
# Recovering the relative end time from physical transition probabilities

Use compactly supported continuous log-mass packets. A single log-mass
coordinate is written as Unit → ℝ to reuse Horizon.shifts. Translation of
that coordinate dilates the positive mass. It is an auxiliary symmetry
of the packet space, not another gravitational gauge constraint.
-/

noncomputable section
namespace Schwarzschild.Clock
open MeasureTheory Filter Stretched Typical Kasner Relational
open scoped InnerProductSpace Topology ComplexConjugate

abbrev Coord := Unit → ℝ
abbrev Packet := Kasner.State (volume : Measure Coord)
def mass (x : Coord) := Real.exp (x ())
theorem cm : Continuous mass := by unfold mass; fun_prop
abbrev V := flow (μ := (volume : Measure Coord)) cm
abbrev shift := Horizon.shift (fun _ : Unit => (1 : ℝ))

/-- The log-mass translation acts as a dilation of physical energy. -/
theorem affine : Stretches shift V 1 where
  first := Horizon.shifts _
  second := Horizon.phases cm
  rate := one_ne_zero
  stretch t s d := Kasner.ext fun x => by
    rw [Horizon.shift_at, flow_at, flow_at, Horizon.shift_at, one_mul]
    congr 2
    simp only [mass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Real.exp_add]
    ring

def coord := (MeasurableEquiv.funUnique Unit ℝ).symm
theorem coord_measure : MeasurePreserving coord dx (volume : Measure Coord) :=
  (volume_preserving_funUnique Unit ℝ).symm _

theorem mem (f : Packet) : MemLp (fun x => f (coord x)) 2 dx :=
  (f.2.1.memLp_of_hasCompactSupport f.2.2).comp_measurePreserving coord_measure

def putPacket : Packet →ₗ[ℂ] H where
  toFun f := (mem f).toLp _
  map_add' f g := MemLp.toLp_add (mem f) (mem g)
  map_smul' z f := MemLp.toLp_const_smul z (mem f)

def j : Packet →ₗᵢ[ℂ] H :=
  putPacket.isometryOfInner fun f g => by
    rw [L2.inner_def, Kasner.inner_eq, ← coord_measure.integral_comp coord.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [(mem f).coeFn_toLp, (mem g).coeFn_toLp] with x a b
    show ⟪putPacket f x, putPacket g x⟫_ℂ = _
    rw [show putPacket f x = f (coord x) from a, show putPacket g x = g (coord x) from b,
      RCLike.inner_apply, mul_comm]

theorem j_ae (f : Packet) : ⇑(j f) =ᵐ[dx] fun x => f (coord x) := (mem f).coeFn_toLp

theorem intertwines (s : ℝ) (f : Packet) : j (V s f) = W s (j f) := by
  apply Lp.ext
  filter_upwards [j_ae (V s f), W_ae s (j f), j_ae f] with x a b c
  rw [a, b, c]
  rfl

/-- The energy is multiplication by positive mass on the packet domain.
    Here the zero functional is a placeholder in the geometry lemma,
    whose proof uses the dynamics only. Physical states are supplied by
    the nonzero packets, via the separately proved realization theorem. -/
theorem model : World W j (fun t => V t) (j.toLinearMap ∘ₗ energy cm) 0 where
  none := dynamics.none
  add := dynamics.add
  cont := dynamics.cont
  stays := intertwines
  still _ _ := rfl
  energy f := by
    have h : HasDerivAt (fun t => V t f) (-Complex.I • energy cm f) 0 :=
      (Kasner.world cm (ψ := 0) (fun _ _ => rfl)).energy f
    have q := (j.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t => j (V t f)) (j (-Complex.I • energy cm f)) 0 at q
    simp only [intertwines, map_smul] at q
    exact q

/-- The two boundary equations also hold as strong L² derivatives here. -/
theorem strong (f : Packet) (u v : ℝ) :
    HasDerivAt (fun t => W (t - v) (j f)) (-Complex.I • W (u - v) (j (energy cm f))) u ∧
    HasDerivAt (fun t => W (u - t) (j f)) (Complex.I • W (u - v) (j (energy cm f))) v := by
  have d (r : ℝ) : HasDerivAt (fun s => W s (j f)) (-Complex.I • W r (j (energy cm f))) r := by
    have h : HasDerivAt (fun s => W s (j f)) (-Complex.I • j (energy cm f)) (r - r) := by
      rw [sub_self]
      exact model.energy _
    have b := ((W r).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
      (h.comp_sub_const r r)
    change HasDerivAt (fun s => W r (W (s - r) (j f))) (W r (-Complex.I • j (energy cm f))) r at b
    simpa only [← dynamics.add, add_sub_cancel, map_smul] using b
  exact ⟨(d _).comp_sub_const u v, by simpa only [neg_smul, neg_neg] using (d _).comp_const_sub u v⟩

/-- Every packet is a derivative of another packet because division by
    eˣ preserves compact support. Closedness of the subspace of fading
    vectors then upgrades the affine estimate on differences. -/
theorem packet_fades (f : Packet) : f ∈ fading V := by
  let z := Kasner.mul (μ := (volume : Measure Coord))
    (g := fun x => Complex.I / (mass x : ℂ)) (continuous_const.div (Complex.continuous_ofReal.comp cm)
      (fun x => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')) f
  have eq : -Complex.I • energy cm z = f := by
    refine Kasner.ext fun x => ?_
    rw [smul_at, energy_at]
    show -Complex.I * ((mass x : ℂ) * (Complex.I / (mass x : ℂ) * f x)) = _
    rw [← mul_assoc (mass x : ℂ), mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (show mass x ≠ 0 from (Real.exp_pos _).ne')),
      ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have h : HasDerivAt (fun t => V t z) (-Complex.I • energy cm z) 0 :=
    (Kasner.world cm (ψ := 0) (fun _ _ => rfl)).energy z
  rw [eq] at h
  refine (fading_closed V).mem_of_tendsto h.tendsto_slope_zero (Eventually.of_forall fun t => ?_)
  rw [zero_add, affine.second.none]
  exact ((fading V).restrictScalars ℝ).smul_mem _ (show V t z - z ∈ fading V from
    fun y => Stretched.fades affine t z y)

/-- Every two compact packets lose overlap at large relative end time. -/
theorem leaves : Untold.Leaves W j := by
  intro x y
  simp only [← intertwines, LinearIsometry.inner_map_map]
  rw [Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨a, ha⟩ := Metric.tendsto_atTop.mp (packet_fades x y) ε pos
  obtain ⟨b, hb⟩ := Metric.tendsto_atTop.mp (packet_fades y x) ε pos
  rw [eventually_comap]
  refine (eventually_ge_atTop (max a b)).mono fun r hr t ht => ?_
  rw [dist_zero_right]
  rcases abs_cases t with ⟨p, _⟩ | ⟨p, _⟩
  · have f := hb t (by linarith [le_max_right a b])
    rwa [dist_zero_right, norm_inner_symm] at f
  · have f := ha (-t) (by linarith [le_max_left a b])
    rwa [dist_zero_right, affine.second.turn, neg_neg] at f

/-- A fixed detector on a compact packet sees the probability tend to zero. -/
theorem late (f g : Packet) : Tendsto (fun s => yes (j f) (W s (j g)))
    (comap (fun s : ℝ => |s|) atTop) (𝓝 0) := by
  have h := ((leaves f g).norm.pow 2).div_const ((‖j f‖ * ‖j g‖) ^ 2)
  simp only [yes, project_born]
  simp only [ray_swap _ (j f)]
  simp only [ray, LinearIsometry.norm_map]
  simpa only [norm_zero, zero_pow two_ne_zero, zero_div, LinearIsometry.norm_map] using h

/-- The orbit used by the earlier metric theorem is exactly the orbit
    of physical packet projections in H. -/
theorem project_orbit (f : Packet) (s : ℝ) :
    project (W s (j f)) = Untold.asked W j (fun _ : Fin 1 => f) s := by
  let c := fun _ : Fin 1 => f
  have r : LinearMap.range (put j c).toLinearMap = Submodule.span ℂ {j f} := by
    have e : LinearMap.range (put j c).toLinearMap = Submodule.map j.toLinearMap (Yes c) := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => ⟨y, y.2, hy⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩
    rw [e]
    simp only [Yes, c, Set.range_const, Submodule.map_span, Set.image_singleton]
    rfl
  refine ContinuousLinearMap.ext fun x => ?_
  show project (W s (j f)) x = W s ((LinearMap.range (put j c).toLinearMap).starProjection (W (-s) x))
  simp only [r]
  rw [project_at, LinearIsometry.norm_map, dynamics.turn, Submodule.starProjection_singleton, map_smul]
  rfl

def gap (y : H) (s t : ℝ) := Real.sqrt (1 - yes (W t y) (W s y))

theorem measurable_distance {y : H} (n : y ≠ 0) (s t : ℝ) :
    gap y s t = ‖project (W s y) - project (W t y)‖ := by
  rw [gap, yes, project_born, transition (vector_ne n s) (vector_ne n t)]

/-- Choose one representative pair of end readings for each difference.
    From the binary transition probabilities between prepared states,
    that difference fits Pace's metric criterion. Every other fit differs
    only by origin, scale and direction. -/
theorem relative_time {f : Packet} (n : f ≠ 0) {R : Type*} (u v : R → ℝ)
    (bij : Function.Bijective (fun r => u r - v r)) :
    (∃ k, Pace.Fits (fun a b => gap (j f) (u a - v a) (u b - v b)) k (fun a => u a - v a)) ∧
    ∀ k (t : R → ℝ), Pace.Fits (fun a b => gap (j f) (u a - v a) (u b - v b)) k t →
      ∃ c d : ℝ, d ≠ 0 ∧ ∀ r, t r = c + d * (u r - v r) := by
  have ne : j f ≠ 0 := fun h => n (j.injective (by rw [h, map_zero]))
  simp only [measurable_distance ne]
  exact Untold.untold model (Untold.far model leaves (c := fun _ : Fin 1 => f) ⟨0, n⟩) bij
    (Q := fun r => project (W (u r - v r) (j f))) (fun r => project_orbit f _)

/-- The physical theory contains actual solutions and distinguishing
    tests. These tests cannot be functions of mass. -/
theorem example_solution :
    ∃ (f : Packet) (Ψ : History) (h : Physical Ψ), f ≠ 0 ∧ data h = j f ∧
      ¬ MassOnly (project (data h)) ∧ yes (data h) (data h) = 1 ∧
      ∀ s : ℝ, s ≠ 0 → yes (data h) (W s (data h)) < 1 := by
  obtain ⟨f, _, n, _⟩ := Origin.bump (0 : Coord) zero_lt_one
  have ne : j f ≠ 0 := fun h => n (j.injective (by rw [h, map_zero]))
  refine ⟨f, prepared (j f), realize (j f), n, onto _, ?_⟩
  rw [onto]
  refine ⟨mixing ne, by rw [yes, project_born, ray_same ne], fun s hs => ?_⟩
  simpa only [dynamics.none] using (strict ne (Ne.symm hs)).2

#print axioms affine
#print axioms strong
#print axioms leaves
#print axioms late
#print axioms measurable_distance
#print axioms relative_time
#print axioms example_solution
end Schwarzschild.Clock
