import RelationalPacket
import RelationalTransition
import Scatters

/- Applying the horizontal rule before reduction gives an orbit of
   physical tests even though the constraint acts trivially after
   reduction. Decay is proved for the reduced dynamics. It is the
   anisotropy momentum continuum that supplies the oscillatory integral. -/
noncomputable section
namespace Relational.Continuum
open MeasureTheory Filter Kasner Stretched Typical
open scoped InnerProductSpace Topology ComplexConjugate

variable {g v : Wave} (unit : ‖g‖ = 1)

def seed (g v : Wave) := η (pack g v)
def test (t : ℝ) (v : Wave) := η (transported unit cω ca cb t v)
def reading (v : Wave) (t : ℝ) := project (test unit t v)

def generator (g : Wave) (x : Pair) := -reduced g ω a b x
theorem cg (g : Wave) : Continuous (generator g) := (reduced_cont g cω a b).neg
abbrev W (g : Wave) := flow (μ := μ) (cg g)
theorem runs (g : Wave) : Motion (W g) := motion _

/-- The reduced physical test has the opposite sign to the horizontal
    frame's compressed Hamiltonian. Its phase depends on anisotropy. -/
theorem reduction (t : ℝ) (v : Wave) : test unit t v = W g t (seed g v) := by
  show η (V t (pack g (flow (reduced_cont g cω a b) (-t) v))) = W g t (η (pack g v))
  rw [η_energy]
  refine Kasner.ext fun x => ?_
  rw [η_at, flow_at, η_at, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  simp only [pack_at, shell, flow_at, generator, neg_mul, mul_neg]
  ring

theorem initial (v : Wave) : test unit 0 v = seed g v := by rw [reduction, (runs g).none]

theorem test_norm (t : ℝ) (v : Wave) : ‖test unit t v‖ = ‖seed g v‖ := by
  rw [reduction, LinearIsometry.norm_map]

theorem test_ne (n : seed g v ≠ 0) (t : ℝ) : test unit t v ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [test_norm]; exact norm_ne_zero_iff.mpr n)

/-- Holding one initial test fixed fixes the whole comparison, even if a
    second horizontal description uses a different rest space. -/
theorem frame_independent {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {P : ℝ → S →ₗᵢ[ℂ] Joint} (rule : Carried.Rule (query g V) Set.univ P) {w : S}
    (agrees : P 0 w = pack g v) (t : ℝ) : η (P t w) = test unit t v := by
  obtain ⟨_, along⟩ := rule.rate w (Set.mem_univ _)
  have same : P 0 w = transported unit cω ca cb 0 v := by
    show P 0 w = V 0 (pack g (flow (reduced_cont g cω a b) (-0) v))
    rw [affine.second.none, neg_zero, (motion _).none, agrees]
  exact congrArg η ((horizontal unit cω ca cb).meets (projects unit affine.second) along same t)

/-- Neither energy gauge shifts nor log-lapse shifts of a state or a
    test can change a physical transition probability. -/
theorem invariant (d e : Joint) (r s u w : ℝ) :
    ray (η (U r (V s d))) (η (U u (V w e))) = ray (η d) (η e) := by
  rw [η_lapse, η_energy, η_lapse, η_energy,
    ray_scale (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ray_swap,
    ray_scale (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ray_swap]

theorem splits (g : Wave) (t : ℝ) (x : Wave) :
    W g t x = phase (-t * mean g b) • flow cω (-(mean g a) * t) x := by
  refine Kasner.ext fun p => ?_
  rw [flow_at, smul_at, flow_at, ← mul_assoc, ← phase_add]
  unfold generator reduced
  congr 2
  ring

include unit in
/-- On the reduced space there is weak decay in both directions for
    every pair of vectors, an obstruction to any recurring packet. -/
theorem escapes : Untold.Leaves (W g) LinearIsometry.id := by
  have h : Untold.Leaves (flow (μ := μ) cω) LinearIsometry.id :=
    Scatters.leaves (ν := (volume : Measure ℝ)) (g := fun s : ℝ => s ^ 2) (by fun_prop)
  have pos := rate unit
  have gr : Tendsto (fun t => -(mean g a) * t) (comap (fun t : ℝ => |t|) atTop)
      (comap (fun t : ℝ => |t|) atTop) := by
    refine tendsto_comap_iff.mpr (tendsto_atTop.2 fun c => ?_)
    filter_upwards [(tendsto_comap : Tendsto (fun t : ℝ => |t|)
      (comap (fun t : ℝ => |t|) atTop) atTop).eventually (eventually_ge_atTop (c / mean g a))] with t ht
    show c ≤ |-(mean g a) * t|
    rw [abs_mul, abs_neg, abs_of_pos pos]
    exact (div_le_iff₀' pos).mp ht
  intro x y
  have fade := tendsto_zero_iff_norm_tendsto_zero.mp ((h x y).comp gr)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (fade.congr fun t => ?_)
  show ‖⟪x, flow cω (-(mean g a) * t) y⟫_ℂ‖ = ‖⟪x, W g t y⟫_ℂ‖
  rw [splits, inner_smul_right, norm_mul, phase_norm, one_mul]

/-- A fixed physical state has vanishing transition probability far away.
    In particular testing the origin on itself gives one there and
    tends to zero in both directions. -/
theorem vanishes (x v : Wave) :
    Tendsto (fun t => ray x (test unit t v)) (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
  have lim : Tendsto (fun t => ⟪x, W g t (seed g v)⟫_ℂ)
      (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := escapes unit _ _
  have h := (lim.norm.pow 2).div_const ((‖x‖ * ‖seed g v‖) ^ 2)
  simpa only [ray, reduction, LinearIsometry.norm_map, norm_zero, zero_pow two_ne_zero, zero_div] using h

/-- The projection on the reduced test, expressed in the notation of
    the existing geometry theorem for one-parameter orbits. -/
theorem orbit (v : Wave) (t : ℝ) :
    reading unit v t = Untold.asked (W g) LinearIsometry.id (fun _ : Fin 1 => seed g v) t := by
  let c := fun _ : Fin 1 => seed g v
  let ι : Wave →ₗᵢ[ℂ] Wave := LinearIsometry.id
  have r : LinearMap.range (put ι c).toLinearMap = Submodule.span ℂ {seed g v} := by
    have e : LinearMap.range (put ι c).toLinearMap = Yes c := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [e]
    simp only [Yes, c, Set.range_const]
  ext x
  show project (test unit t v) x = W g t ((LinearMap.range (put ι c).toLinearMap).starProjection (W g (-t) x))
  simp only [r]
  rw [reduction, project_at, LinearIsometry.norm_map, (runs g).turn,
    Submodule.starProjection_singleton, map_smul]
  rfl

include unit in
theorem distant (n : seed g v ≠ 0) :
    Untold.Far (W g) LinearIsometry.id (fun _ : Fin 1 => seed g v) :=
  Untold.far (world (cg g) (ψ := 0) fun _ _ => rfl) (escapes unit) ⟨0, n⟩

theorem distinct (n : seed g v ≠ 0) : Function.Injective (reading unit v) := by
  intro s t h
  have w := world (μ := μ) (cg g) (ψ := 0) fun _ _ => rfl
  apply sub_eq_zero.mp
  apply Untold.once w (distant unit n)
  have e := Untold.moved w (fun _ : Fin 1 => seed g v) s t
  rw [orbit, orbit] at h
  rw [h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at e
  exact e

theorem distinguish (n : seed g v ≠ 0) {s t : ℝ} (ne : s ≠ t) :
    ray (test unit s v) (test unit t v) < 1 := by
  refine ray_lt (test_ne unit n s) (test_ne unit n t) ?_
  rintro ⟨z, ez⟩
  have nz : z ≠ 0 := fun e => test_ne unit n s (by rw [ez, e, zero_smul])
  exact ne (distinct unit n (by rw [reading, reading, ez, project_scale nz]))

/-- The input to calibration is a set of physical projections with
    ordinary operator distance. No time labels occur in its definition. -/
abbrev Settings (v : Wave) := Set.range (reading unit v)
def separation (v : Wave) (p q : Settings unit v) : ℝ := ‖p.val - q.val‖

theorem operational (n : seed g v ≠ 0) (s t : ℝ) :
    ‖reading unit v s - reading unit v t‖ =
      Real.sqrt (1 - ‖reading unit v t (test unit s v)‖ ^ 2 / ‖test unit s v‖ ^ 2) := by
  rw [reading, reading, project_born]
  exact transition (test_ne unit n s) (test_ne unit n t)

/-- **A real-line clock in the physical solution space.** For the bare
    set of physical yes/no tests there is a bijective time calibration.
    All calibrations satisfying the metric criteria agree up to origin,
    scale and orientation. -/
theorem intrinsic (n : seed g v ≠ 0) :
    ∃ τ : Settings unit v → ℝ, (∀ s, τ ⟨reading unit v s, s, rfl⟩ = s) ∧
      (∃ κ, Pace.Fits (separation unit v) κ τ) ∧
      ∀ (κ : ℝ) (σ : Settings unit v → ℝ), Pace.Fits (separation unit v) κ σ →
        ∃ a b : ℝ, b ≠ 0 ∧ ∀ p, σ p = a + b * τ p := by
  let e := Equiv.ofInjective (reading unit v) (distinct unit n)
  refine ⟨e.symm, fun s => e.symm_apply_apply s, ?_⟩
  refine Untold.untold (world (μ := μ) (cg g) (ψ := 0) fun _ _ => rfl)
    (distant unit n) e.symm.bijective (Q := fun p => p.val) ?_
  intro p
  rw [← orbit unit]
  exact congrArg Subtype.val (e.apply_symm_apply p).symm

/-- The same distances, hence the same time, in any isometric realization
    of the test space, including its Hilbert completion. -/
theorem completion_distance {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (j : Wave →ₗᵢ[ℂ] K) (n : seed g v ≠ 0) (s t : ℝ) :
    ‖project (j (test unit s v)) - project (j (test unit t v))‖ =
      ‖reading unit v s - reading unit v t‖ := by
  have nz : ∀ r, j (test unit r v) ≠ 0 := fun r h => test_ne unit n r (j.injective (by rw [h, map_zero]))
  rw [transition (nz s) (nz t), ray_embed, reading, reading, transition (test_ne unit n s) (test_ne unit n t)]

#print axioms reduction
#print axioms frame_independent
#print axioms invariant
#print axioms escapes
#print axioms vanishes
#print axioms distinguish
#print axioms operational
#print axioms intrinsic
#print axioms completion_distance
end Relational.Continuum
