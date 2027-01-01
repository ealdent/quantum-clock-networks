import Transverse

/-!
# Distributional solutions for a noncompact transverse group

One integrable matrix coefficient with nonzero integral suffices. Restrict
the test domain to the vectors for which this integral exists. The domain
is dense because it contains every energy difference and all fixed vectors.
For a self-overlap and infinite group volume the resulting functional is
necessarily unbounded for the original physical norm.
-/

namespace Transverse
open Typical Bare Beats Filter Generate Solved Stretched MeasureTheory Zoom Lengths
open scoped InnerProductSpace Topology ENNReal

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {D : Submodule ℂ J} {H : Type*} [MeasurableSpace H]

section Test

variable (μ : Measure H) (g : D →ₗ[ℂ] H → ℂ)

/-- Restrict the test domain by integrability, keeping it a subspace of the
original kinematic space. -/
def Test : Submodule ℂ J where
  carrier := {z | ∃ h : z ∈ D, Integrable (g ⟨z, h⟩) μ}
  zero_mem' := ⟨D.zero_mem, by change Integrable (g 0) μ; rw [map_zero]; exact integrable_zero _ _ _⟩
  add_mem' := fun ⟨hx, ix⟩ ⟨hy, iy⟩ => ⟨D.add_mem hx hy, by
    change Integrable (g (⟨_, hx⟩ + ⟨_, hy⟩)) μ
    rw [map_add]; exact ix.add iy⟩
  smul_mem' z _ := fun ⟨hx, ix⟩ => ⟨D.smul_mem z hx, by
    change Integrable (g (z • ⟨_, hx⟩)) μ
    rw [map_smul]; exact ix.smul z⟩

theorem test_le : Test μ g ≤ D := fun _ h => h.choose

def embed := Submodule.inclusion (test_le μ g)

theorem test_integrable (d : Test μ g) : Integrable (g (embed μ g d)) μ :=
  d.2.choose_spec

/-- The group integral as a linear functional on the restricted domain. -/
noncomputable def average : Test μ g →ₗ[ℂ] ℂ where
  toFun d := ∫ a, g (embed μ g d) a ∂μ
  map_add' d f := by
    rw [map_add, map_add]
    exact integral_add (test_integrable μ g d) (test_integrable μ g f)
  map_smul' z d := by
    rw [map_smul, map_smul]
    exact integral_smul z (g (embed μ g d))

end Test

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : E → J →ₗᵢ[ℂ] J} {V : ℝ → J →ₗᵢ[ℂ] J} {k : E →ₗ[ℝ] ℝ} {v : E}
variable [AddCommGroup H] {e : H →+ E}

/-- Coordinates on the subgroup that preserves the lapse. -/
structure Plane (e : H →+ E) (k : E →ₗ[ℝ] ℝ) : Prop where
  flat : ∀ a, k (e a) = 0
  full : ∀ x, k x = 0 → ∃ a, e a = x

/-- Observe the solution vector from one fixed probe under the translations. -/
def overlap (T : E → J →ₗᵢ[ℂ] J) (e : H →+ E) (c : J) (η : D →ₗ[ℂ] J) :
    D →ₗ[ℂ] H → ℂ where
  toFun d a := ⟪c, T (e a) (η d)⟫_ℂ
  map_add' x y := funext fun a => by
    simp only [map_add, inner_add_right, Pi.add_apply]
  map_smul' z x := funext fun a => by
    simp only [map_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

omit [MeasurableSpace H] in
/-- Splitting a translation produces a translated coefficient and exactly
one dilation factor. -/
theorem split_shift [CompleteSpace J] (p : Shifts T V k) (hv : k v = 1)
    (b : Plane e k) (a : H) (t : ℝ) (d : Clear (along T v) p.energy) :
    ∃ hd : T (e a + t • v) (d : J) ∈ Clear (along T v) p.energy,
      left (along T v) p.energy ⟨_, hd⟩ =
      ((Real.exp (t / 2) : ℝ) : ℂ) • T (e a) (left (along T v) p.energy d) := by
  obtain ⟨ha, ea⟩ := left_flow (p.axis hv) t d
  obtain ⟨hb, eb⟩ := left_comm (p.axis hv) (T (e a)) (p.swap (b.flat a))
    (fun s z => p.commute (e a) (s • v) z) ⟨_, ha⟩
  rw [p.add]
  exact ⟨hb, eb.trans (by rw [ea, map_smul])⟩

/-- Energy differences and fixed vectors lie in the kernel of the limit.
Any test domain containing that kernel therefore satisfies the density
criterion and contains the returning and nonreturning vectors used below. -/
theorem large_of_kernel {U : ℝ → J →ₗᵢ[ℂ] J} (h : Stretches U V 1)
    (keep : ∀ d : Clear U h.second, left U h.second d = 0 → (d : J) ∈ D) :
    still V ≤ D ∧ ∀ (s : ℝ) (z : Dom V), V s (z : J) - z ∈ D := by
  constructor
  · intro z hz
    refine keep ⟨_, clear_still h hz⟩ (left_eq ?_)
    have l : ∀ r, lens h.second (U r z) = 0 := fun r => by
      have := h.stretch r (Real.exp (-r) * 1) z
      rw [one_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, hz] at this
      rw [lens_at, ← this, sub_self, map_zero]
    simp [glimpse, l]
  · intro s z
    exact keep ⟨_, clear_change h s z⟩ (left_eq (Lengths.gone h s z))

theorem test_large (μ : Measure H) (e : H →+ E) (c : J) (p : Shifts T V k) (hv : k v = 1) :
    let D := Test μ (overlap T e c (left (along T v) p.energy))
    still V ≤ D ∧ ∀ (s : ℝ) (z : Dom V), V s (z : J) - z ∈ D := by
  refine large_of_kernel (p.axis hv) fun d ed => ⟨d.2, ?_⟩
  change Integrable (fun a => ⟪c, T (e a) (left (along T v) p.energy d)⟫_ℂ) μ
  simp [ed]

variable [CompleteSpace J] [MeasurableAdd H] {μ : Measure H} [μ.IsAddRightInvariant]

/-- The energy motion and all translations act on one dense domain.
The coefficient may pair two different vectors. -/
theorem averaged_joint (p : Shifts T V k) (hv : k v = 1) (b : Plane e k)
    (c : J) (d : Clear (along T v) p.energy)
    (nonzero : (∫ a, ⟪c, T (e a) (left (along T v) p.energy d)⟫_ℂ ∂μ) ≠ 0) :
    Joint T V k _ (average μ (overlap T e c (left (along T v) p.energy))) := by
  let η := left (along T v) p.energy
  let g := overlap T e c η
  obtain ⟨st, dif⟩ := test_large μ e c p hv
  refine ⟨fun _ h => (test_le μ g h).1, nearly p.energy st dif, ?_, ?_, ?_⟩
  · have hd : Integrable (g d) μ := by
      by_contra bad
      exact nonzero (integral_undef bad)
    exact fun z => nonzero (LinearMap.congr_fun z ⟨d, d.2, hd⟩)
  · intro s y
    obtain ⟨hy, ey⟩ := left_move (p.axis hv) s (embed μ g y)
    have eq : g ⟨_, hy⟩ = g (embed μ g y) := funext fun a => by
      change ⟪c, T (e a) (left (along T v) p.energy ⟨_, hy⟩)⟫_ℂ = _
      rw [ey]; rfl
    have iy : Integrable (g ⟨_, hy⟩) μ := eq.symm ▸ test_integrable μ g y
    refine ⟨⟨hy, iy⟩, ?_⟩
    exact congrArg (fun f : H → ℂ => ∫ a, f a ∂μ) eq
  · intro x y
    obtain ⟨a, ha⟩ := b.full (x - k x • v) (by
      rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self])
    obtain ⟨hy, ey⟩ := split_shift p hv b a (k x) (embed μ g y)
    rw [ha, sub_add_cancel] at hy
    simp only [ha, sub_add_cancel] at ey
    have eq : g ⟨_, hy⟩ = fun r => (Real.exp (k x / 2) : ℝ) * g (embed μ g y) (r + a) := by
      ext r
      change ⟪c, T (e r) (left (along T v) p.energy ⟨_, hy⟩)⟫_ℂ =
        _ * ⟪c, T (e (r + a)) (η (embed μ g y))⟫_ℂ
      rw [ey, map_smul, inner_smul_right, map_add, p.add, ha]
    have iy : Integrable (g ⟨_, hy⟩) μ := by
      rw [eq]; exact ((test_integrable μ g y).comp_add_right a).const_mul _
    refine ⟨⟨hy, iy⟩, ?_⟩
    show (∫ r, g ⟨_, hy⟩ r ∂μ) = _ * (∫ r, g (embed μ g y) r ∂μ)
    rw [eq, integral_const_mul, integral_add_right_eq_self]

omit [AddCommGroup H] [CompleteSpace J] [MeasurableAdd H] [μ.IsAddRightInvariant] in
/-- No nonzero constant is a uniform limit of integrable functions on an
infinite measure space. Here uniform approximation comes from isometry. -/
theorem orthogonal_of_infinite (infinite : ¬ IsFiniteMeasure μ)
    {W : H → J →ₗᵢ[ℂ] J} {η : D →ₗ[ℂ] J} {c z : J}
    (hc : c ∈ (LinearMap.range η).topologicalClosure) (fixed : ∀ a, W a c = c)
    (all : ∀ d, Integrable (fun a => ⟪z, W a (η d)⟫_ℂ) μ) : ⟪c, z⟫_ℂ = 0 := by
  apply inner_eq_zero_symm.mp
  by_contra nz
  let δ := ‖⟪z, c⟫_ℂ‖ / 2
  have pos : 0 < δ := half_pos (norm_pos_iff.mpr nz)
  have z0 : 0 < ‖z‖ := norm_pos_iff.mpr fun h => nz (by rw [h, inner_zero_left])
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hc
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hc (δ / ‖z‖) (div_pos pos z0)
  rw [dist_eq_norm, lt_div_iff₀' z0] at hd
  have dom : ∀ a, δ ≤ ‖⟪z, W a (η d)⟫_ℂ‖ := fun a => by
    have s : ‖⟪z, c⟫_ℂ - ⟪z, W a (η d)⟫_ℂ‖ < δ := by
      rw [← inner_sub_right]
      refine (norm_inner_le_norm _ _).trans_lt ?_
      rwa [show c - W a (η d) = W a (c - η d) by rw [map_sub, fixed], LinearIsometry.norm_map]
    unfold δ at *
    linarith [norm_sub_norm_le ⟪z, c⟫_ℂ ⟪z, W a (η d)⟫_ℂ]
  apply infinite
  apply (integrable_const_iff_isFiniteMeasure pos.ne').mp
  exact (all d).norm.mono' aestronglyMeasurable_const
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs, abs_of_pos pos]; exact dom a)

/-- **The noncompact case gives a genuinely different solution.** With
infinite group volume, a nonzero integrated self-overlap gives a functional
unbounded in the old solution norm, even on the restricted domain. -/
theorem average_unbounded (p : Shifts T V k) (hv : k v = 1) (b : Plane e k)
    (infinite : ¬ IsFiniteMeasure μ) (d : Clear (along T v) p.energy)
    (nonzero : (∫ a, ⟪left (along T v) p.energy d,
      T (e a) (left (along T v) p.energy d)⟫_ℂ ∂μ) ≠ 0) :
    let η := left (along T v) p.energy
    let g := overlap T e (η d) η
    ¬ BoundedBy (η ∘ₗ embed μ g) (average μ g) := by
  let η := left (along T v) p.energy
  let g := overlap T e (η d) η
  let F := η ∘ₗ embed μ g
  have q := averaged_joint p hv b (η d) d nonzero
  change ¬ BoundedBy F (average μ g)
  intro bd
  obtain ⟨c, hc, neutral, _, rep⟩ := neutral_on p hv (test_le μ g) q bd
  have fixed : ∀ a, T (e a) c = c := fun a => neutral _ (b.flat a)
  have orth := orthogonal_of_infinite (W := fun a => T (e a)) (z := η d) infinite hc
    fixed (test_integrable μ g)
  have hd : Integrable (g d) μ := by by_contra bad; exact nonzero (integral_undef bad)
  let y : Test μ g := ⟨d, d.2, hd⟩
  exact nonzero ((rep y).symm.trans orth)

/-- The clock conclusion survives restriction to the integrable tests.
The movement of the energy motion follows from the same nonzero integral. -/
theorem averaged_clocks (p : Shifts T V k) (hv : k v = 1) (b : Plane e k)
    (c : J) (d : Clear (along T v) p.energy)
    (nonzero : (∫ a, ⟪c, T (e a) (left (along T v) p.energy d)⟫_ℂ ∂μ) ≠ 0)
    {S : Type} [Fintype S] (n : S → ℕ) :
    let g := overlap T e c (left (along T v) p.energy)
    let D := Test μ g
    Chance.Sure {f : ∀ i, Fin (n i + 2) → D |
      (∀ i, Tells V D.subtypeₗᵢ (average μ g) (f i)) ∧
      ∀ i j, i ≠ j → Jointly.OneTime V D.subtypeₗᵢ (f i) (f j)} := by
  have moves : ∃ s z, V s z ≠ z := by
    by_contra! no
    have z := inner_self_eq_zero.mp (rejects p.energy (c := left (along T v) p.energy d)
      (fun s => no s _) d)
    exact nonzero (by simp [z])
  let g := overlap T e c (left (along T v) p.energy)
  have q := averaged_joint p hv b c d nonzero
  obtain ⟨st, dif⟩ := test_large μ e c p hv
  obtain ⟨s, z, hz⟩ := p.energy.moved moves
  have ne : (⟨V s (z : J) - z, dif s z⟩ : Test μ g) ≠ 0 :=
    fun eq => hz (Subtype.ext (congrArg (fun y : Test μ g => (y : J)) eq))
  exact Zoom.tells p.energy q.energies q.dense st
    (Stretched.away (p.axis hv) ne (a := s) (z := (z : J)) rfl) q.some q.energy n

omit [CompleteSpace J] [MeasurableAdd H] [μ.IsAddRightInvariant] in
/-- A continuous nonnegative real part, positive at zero, is an easy
way of checking the noncancellation hypothesis. -/
theorem overlap_positive [TopologicalSpace H] [μ.IsOpenPosMeasure]
    (p : Shifts T V k) (e : H →+ E) {z : J} (nz : z ≠ 0)
    (cont : Continuous fun a => T (e a) z)
    (integ : Integrable (fun a => ⟪z, T (e a) z⟫_ℂ) μ)
    (pos : ∀ a, 0 ≤ (⟪z, T (e a) z⟫_ℂ).re) :
    (∫ a, ⟪z, T (e a) z⟫_ℂ ∂μ) ≠ 0 := by
  have zero : T 0 z = z := by simpa [along] using (p.line 0).none z
  have at0 : RCLike.re ⟪z, T (e 0) z⟫_ℂ ≠ 0 := by
    rw [map_zero, zero, inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr nz)
  have h := integral_pos_of_integrable_nonneg_nonzero
    (Complex.continuous_re.comp (continuous_const.inner cont)) integ.re pos at0
  intro eq
  change 0 < ∫ a, RCLike.re ⟪z, T (e a) z⟫_ℂ ∂μ at h
  rw [integral_re integ, eq, map_zero] at h
  exact lt_irrefl _ h

/-- The finite-norm criterion fails and a distributional joint state on a
dense subdomain succeeds. The test space and the physical norm are explicit. -/
def Separation (p : Shifts T V k) (v : E) (e : H →+ E) (μ : Measure H) : Prop :=
  let η := left (along T v) p.energy
  (∀ (B : Submodule ℂ J) (i : B ≤ Clear (along T v) p.energy) (ψ : B →ₗ[ℂ] ℂ),
    Joint T V k B ψ → ¬ BoundedBy (η ∘ₗ Submodule.inclusion i) ψ) ∧
  ∃ d, let g := overlap T e (η d) η
       let D := Test μ g
       let ψ := average μ g
       Joint T V k D ψ ∧ ¬ BoundedBy (η ∘ₗ embed μ g) ψ ∧
       ∀ (S : Type) [Fintype S] (n : S → ℕ),
         Chance.Sure {f : ∀ i, Fin (n i + 2) → D |
           (∀ i, Tells V D.subtypeₗᵢ ψ (f i)) ∧
           ∀ i j, i ≠ j → Jointly.OneTime V D.subtypeₗᵢ (f i) (f j)}

theorem separation_of_overlap (p : Shifts T V k) (hv : k v = 1) (b : Plane e k)
    (infinite : ¬ IsFiniteMeasure μ) (none : neutral T k = ⊥)
    (d : Clear (along T v) p.energy)
    (nz : (∫ a, ⟪left (along T v) p.energy d,
      T (e a) (left (along T v) p.energy d)⟫_ℂ ∂μ) ≠ 0) : Separation p v e μ := by
  let η := left (along T v) p.energy
  constructor
  · intro B i ψ q bd
    obtain ⟨z, _, hz, ⟨s, hs⟩, _⟩ := neutral_on p hv i q bd
    rw [none, Submodule.mem_bot] at hz
    exact hs (by rw [hz, map_zero])
  · exact ⟨d, averaged_joint p hv b (η d) d nz, average_unbounded p hv b infinite d nz,
      fun _ _ n => averaged_clocks p hv b (η d) d nz n⟩

#print axioms separation_of_overlap
#print axioms split_shift
#print axioms test_large
#print axioms averaged_joint
#print axioms average_unbounded
#print axioms averaged_clocks
#print axioms overlap_positive

end Transverse
