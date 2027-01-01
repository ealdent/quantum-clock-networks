import TorusGravitonSurveyAccuracy
import TorusGravitonEdgeQuiet

/-! # Quiet evolution on every norm-compact unit family

Finite particle approximations give the result on a dense set. Unitarity
and the uniform probe bound permit approximation before taking h to zero.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusAtlas.Clip.Boundary (particles)
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open Sample (Hilbert)
open Edge (travel travel_unit)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h M ε η δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {B : Set Hilbert}
  {y z : Hilbert} {f : Labels → ℝ}

private def Works (w : Window u a) (ρ : TorusQuantum.Width) (P : Osgood.Probe AllMode)
    (h ε : ℝ) (y : Hilbert) : Prop :=
  ∀ β : ScaleTT.Frame, Matched s β → ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
    let v := (travel β ρ w h x y t).val
    ‖(P.dilate (Real.sqrt h)).op v - (P.value 0:ℂ) • v‖ < ε

private theorem finite_works (w : Window u a) (ρ : TorusQuantum.Width)
    (P : Osgood.Probe AllMode) (hp : ContinuousAt P.value 0) (hy : y ∈ particles)
    (hu : ‖y‖ = 1) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Works w ρ P h ε y := by
  obtain ⟨N,hN⟩ := finite_mode_cap hy
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    Edge.cap_limit.eventually (eventually_ge_atTop N),
    Edge.quiet_probe w ρ P hp hε] with h ha hn he β hm
  refine he β hm _ (Edge.cap_budget ha.1 ha.2) y hu ?_
  intro j S
  exact (hN j S).trans (Nat.cast_le.mpr hn)

private def tol (P : Osgood.Probe AllMode) (ε : ℝ) :=
  (ε/2) / (P.cap + |P.value 0| + 1)

private theorem tol_pos (P : Osgood.Probe AllMode) (hε : 0 < ε) : 0 < tol P ε := by
  have hc := (abs_nonneg _).trans (P.bounded 0)
  unfold tol
  positivity

private theorem near_works {P : Osgood.Probe AllMode} (hz : Works w ρ P h (ε/2) z)
    (hn : ‖y-z‖ < tol P ε) : Works w ρ P h ε y := by
  intro β hm x t hx ht
  let U := P.dilate (Real.sqrt h)
  let v := (travel β ρ w h x y t).val
  let u := (travel β ρ w h x z t).val
  let d := (P.value 0:ℂ)
  have he : ‖v-u‖ = ‖y-z‖ := travel_diff β ρ w h x t y z
  have hc := (abs_nonneg _).trans (P.bounded 0)
  have hn' := (lt_div_iff₀' (by positivity : 0 < P.cap + |P.value 0| + 1)).mp hn
  have he₁ : ‖U.op v - U.op u‖ ≤ P.cap * ‖y-z‖ := by
    rw [← map_sub,← he]
    exact U.op.le_of_opNorm_le U.norm_le _
  have he₂ : ‖d • u - d • v‖ = |P.value 0| * ‖y-z‖ := by
    rw [norm_sub_rev,← smul_sub,norm_smul,he,Complex.norm_real,Real.norm_eq_abs]
  have h₀ : ‖U.op u - d • u‖ < ε/2 := hz β hm x t hx ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U.op u) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add he₁ (norm_sub_le_norm_sub_add_norm_sub _ (d • u) _)) ?_
  change P.cap * ‖y-z‖ + (‖U.op u - d • u‖ + ‖d • u - d • v‖) < ε
  linarith only [hn',norm_nonneg (y-z),he₂,h₀]

private theorem unit_works (w : Window u a) (ρ : TorusQuantum.Width)
    (P : Osgood.Probe AllMode) (hp : ContinuousAt P.value 0) (hu : ‖y‖ = 1) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Works w ρ P h ε y := by
  obtain ⟨z,hz,hzu,hn⟩ := nearby hu (tol_pos P hε)
  filter_upwards [finite_works w ρ P hp hz hzu (half_pos hε)] with h hh
  exact near_works hh hn

/-- Strong concentration of the full anti-Wick operator, allowing raw
tests that need not preserve the physical subspace. -/
theorem probe_uniform (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (P : Osgood.Probe AllMode) (hp : ContinuousAt P.value 0) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        let v := (travel β ρ w h x y t).val
        ‖(P.dilate (Real.sqrt h)).op v - (P.value 0:ℂ) • v‖ < ε := by
  obtain ⟨R,hsub,hR,hcov⟩ := hB.finite_cover_balls (tol_pos P hε)
  have hy := (eventually_all_finite hR).mpr (fun y hy =>
    unit_works w ρ P hp (hu y (hsub hy)) (half_pos hε))
  filter_upwards [hy] with h hh y hy'
  obtain ⟨z,hzr,hn⟩ := mem_iUnion₂.mp (hcov hy')
  rw [Metric.mem_ball,dist_eq_norm] at hn
  exact near_works (hh z hzr) hn

theorem strong_uniform (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (P : Detector) (hp : ContinuousAt P.value 0) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        let v := travel β ρ w h x y t
        ‖(P.dilate (Real.sqrt h)).act v - (P.value 0:ℂ) • v‖ < ε :=
  probe_uniform w ρ hB hu P.toProbe hp hε

/-- Full Husimi expectations for any bounded measurable test continuous
at the origin. There is no occupation or energy hypothesis on the family. -/
theorem quiet_uniform (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hp : ContinuousAt f 0) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        |Packet.husimi (travel β ρ w h x y t) h f - f 0| < ε := by
  let P : Osgood.Probe AllMode := ⟨f,hf,M,hb⟩
  filter_upwards [probe_uniform w ρ hB hu P hp hε] with h he y hy β hm x t hx ht
  let v := travel β ρ w h x y t
  have hv : ‖v.val‖ = 1 := travel_unit β ρ w h x t (hu y hy)
  have hμ : (Packet.husimi v h f:ℂ) = ⟪v.val,(P.dilate (Real.sqrt h)).op v.val⟫_ℂ :=
    (diagonal _ (P.dilate (Real.sqrt h)).measurable (P.dilate (Real.sqrt h)).bounded v.val).symm
  have hs := norm_inner_le_norm (𝕜:=ℂ) v.val
    ((P.dilate (Real.sqrt h)).op v.val - (f 0:ℂ) • v.val)
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv,one_mul,
    RCLike.ofReal_one,one_pow,mul_one,← hμ,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at hs
  exact hs.trans_lt (he y hy β hm x t hx ht)

#print axioms probe_uniform
#print axioms strong_uniform
#print axioms quiet_uniform

end ADM.Quantum.Osgood.Pair.Survey
