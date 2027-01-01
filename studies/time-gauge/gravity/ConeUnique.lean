import ConeDomain
import ConeClassicalUnique
import ConeInner

/-! # Cauchy uniqueness, without a condition at spatial infinity

The differential equation plus its two initial data determine a joint
field everywhere. Strip support is used only when forming integrals.
-/
noncomputable section
namespace ADM.Cone.KG
open Set
set_option maxHeartbeats 650000

variable {v κ : ℝ} {U : ℝ × ℝ → ℝ} {g h : ℝ → ℂ} {f : Field}

theorem evolution_unique (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (hf : ContDiff ℝ 2 f)
    (he : ∀ p, dt (dt f) p = (v:ℂ)^2 * dx (dx f) p - (U p:ℂ) * f p)
    (h0 : ∀ x, f (0,x) = g x) (h1 : ∀ x, dt f (0,x) = h x) :
    f = evolution v U g h := by
  let w := f ∘ back v
  have hw : ContDiff ℝ 2 w := hf.comp (f := back v) (by unfold back; fun_prop)
  have e : w ∘ null v = f := funext fun p => congrArg f (back_null hv p)
  have hm := (wave_iff hw hv U).mp (by rwa [e])
  have d (x : ℝ) : w (x,x) = g x := by
    rw [← h0, ← e, Function.comp_apply, null_zero]
  have l (x : ℝ) : (v:ℂ) * (dt w (x,x) - dx w (x,x)) = h x := by
    rw [← h1, ← e, null_dt (hw.differentiable (by norm_num))]
    simp only [null_zero]
  have hw' := series_unique hv (coefficient_c1 v hu) hg hh hw hm d l
  exact e.symm.trans (congrArg (· ∘ null v) hw')

theorem global_cauchy (hv : v ≠ 0) (hu : ContDiff ℝ 1 U)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) :
    ∃! f : Field, ContDiff ℝ 2 f ∧
      (∀ p, dt (dt f) p = (v:ℂ)^2 * dx (dx f) p - (U p:ℂ) * f p) ∧
      (∀ x, f (0,x) = g x) ∧ (∀ x, dt f (0,x) = h x) :=
  ⟨_, ⟨evolution_c2 v hu hg hh, evolution_eq hv hu hg hh, evolution_trace v hu hg hh,
    evolution_velocity hv hu hg hh⟩,
    fun _ hf => evolution_unique hv hu hg hh hf.1 hf.2.1 hf.2.2.1 hf.2.2.2⟩

theorem trace_injective (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (κ : ℝ) :
    TraceInjective v U κ := by
  apply traceInjective_of_zero_data
  intro f hf h0 h1
  have h := Solves.zero v U
  have e := global_cauchy hv hu (g := fun _ => 0) (h := fun _ => 0) contDiff_const contDiff_const
  exact e.unique ⟨hf.smooth, hf.eqn, h0, h1⟩
    ⟨h.smooth, h.eqn, fun _ => rfl, fun _ => by simp [dt]⟩

theorem every_slice_injective (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (hk : κ ≠ 0) (t : ℝ) :
    Function.Injective (snapshot (v := v) (U := U) (κ := κ) t) :=
  snapshot_injective hk (trace_injective hv hu κ) t

def initialVelocity (κ : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Complex.I * (κ:ℂ) - 1/2) * g x

theorem initialVelocity_c1 (κ : ℝ) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (initialVelocity κ g) :=
  contDiff_const.mul (hg.of_le (by norm_num))

theorem initialVelocity_support (κ : ℝ) (sg : HasCompactSupport g) :
    HasCompactSupport (initialVelocity κ g) :=
  HasCompactSupport.mul_left (f := fun _ => Complex.I * (κ:ℂ) - 1/2) sg

def evolve (v : ℝ) (U : ℝ × ℝ → ℝ) (κ : ℝ) (g : ℝ → ℂ) : Field :=
  evolution v U g (initialVelocity κ g)

theorem evolve_selected (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (κ : ℝ)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) :
    evolve v U κ g ∈ selected v U κ := by
  have hh := initialVelocity_c1 κ hg
  refine ⟨evolution_solves hv hu hg hh sg (initialVelocity_support κ sg), fun x => ?_⟩
  unfold evolve
  rw [evolution_velocity hv hu hg hh, evolution_trace v hu hg hh]
  rfl

theorem initial_range (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (κ : ℝ) (g : ℝ → ℂ) :
    g ∈ Set.range (snapshot (v := v) (U := U) (κ := κ) 0) ↔
      ContDiff ℝ 2 g ∧ HasCompactSupport g := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f.2.1.smooth.comp (f := fun x => (0,x)) (contDiff_const.prodMk contDiff_id),
      f.2.1.support.compact 0⟩
  · rintro ⟨hg,sg⟩
    exact ⟨⟨_,evolve_selected hv hu κ hg sg⟩, funext (evolution_trace v hu hg (initialVelocity_c1 κ hg))⟩

#print axioms evolution_unique
#print axioms global_cauchy
#print axioms trace_injective
#print axioms every_slice_injective
#print axioms evolve_selected
#print axioms initial_range
end ADM.Cone.KG
