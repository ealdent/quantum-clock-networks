import ConeLinear
import Mathlib.Analysis.InnerProductSpace.Defs

/-! # A conserved inner product on the selected solution space

The polarized form is positive semidefinite before uniqueness is
assumed. Injectivity of the initial trace makes the norm definite and
every restriction to a time slice injective. No completion is asserted.
-/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 640000

abbrev State (v : ℝ) (U : ℝ × ℝ → ℝ) (κ : ℝ) := ↥(selected v U κ)

variable {κ v : ℝ} {U : ℝ × ℝ → ℝ}

def snapshot (t : ℝ) : State v U κ →ₗ[ℂ] (ℝ → ℂ) where
  toFun f := fun x => f.1 (t,x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem snapshot_injective (hk : κ ≠ 0) (hu : TraceInjective v U κ) (t : ℝ) :
    Function.Injective (snapshot (v := v) (U := U) (κ := κ) t) := by
  intro f g h
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply hu (f-g).1 (f-g).2.1 (f-g).2.2
  by_contra! h0
  obtain ⟨x,hx⟩ := slice_nonzero hk (f-g).2.1 (f-g).2.2 h0 t
  exact hx (congrFun (show snapshot t (f-g) = 0 by rw [map_sub, h, sub_self]) x)

def form (t : ℝ) (f g : State v U κ) := pairing κ f.1 g.1 t

theorem form_eq (hk : κ ≠ 0) (t : ℝ) (f g : State v U κ) :
    form t f g = ∫ x : ℝ, star (f.1 (0,x)) * g.1 (0,x) :=
  pairing_eq hk f.2.1 g.2.1 f.2.2 g.2.2 t

theorem form_conserved (t s : ℝ) (f g : State v U κ) : form t f g = form s f g := by
  rw [form, form, pairing, pairing, conserved f.2.1 g.2.1 t s]

private theorem trace_pair_integrable (f g : State v U κ) :
    Integrable (fun x : ℝ => star (f.1 (0,x)) * g.1 (0,x)) := by
  have c (a : State v U κ) : Continuous (fun x : ℝ => a.1 (0,x)) :=
    a.2.1.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact ((c f).star.mul (c g)).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (g.2.1.support.compact 0))

theorem form_conj (hk : κ ≠ 0) (t : ℝ) (f g : State v U κ) :
    star (form t g f) = form t f g := by
  rw [form_eq hk, form_eq hk, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul, starRingEnd_apply, star_star, mul_comm]

theorem form_add_left (hk : κ ≠ 0) (t : ℝ) (f g h : State v U κ) :
    form t (f+g) h = form t f h + form t g h := by
  rw [form_eq hk, form_eq hk, form_eq hk, ← integral_add (trace_pair_integrable f h)
    (trace_pair_integrable g h)]
  simp only [Submodule.coe_add, Pi.add_apply, star_add, add_mul]

theorem form_smul_left (hk : κ ≠ 0) (t : ℝ) (f g : State v U κ) (c : ℂ) :
    form t (c • f) g = star c * form t f g := by
  rw [form_eq hk, form_eq hk, ← integral_const_mul]
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, star_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  ring

theorem form_add_right (hk : κ ≠ 0) (t : ℝ) (f g h : State v U κ) :
    form t f (g+h) = form t f g + form t f h := by
  rw [← form_conj hk t f (g+h), form_add_left hk, star_add, form_conj hk, form_conj hk]

theorem form_smul_right (hk : κ ≠ 0) (t : ℝ) (f g : State v U κ) (c : ℂ) :
    form t f (c • g) = c * form t f g := by
  rw [← form_conj hk t f (c • g), form_smul_left hk, star_mul, star_star,
    form_conj hk, mul_comm]

def semiCore (hk : κ ≠ 0) (v : ℝ) (U : ℝ × ℝ → ℝ) :
    PreInnerProductSpace.Core ℂ (State v U κ) where
  inner := form 0
  conj_inner_symm f g := form_conj hk 0 f g
  re_inner_nonneg f := pairing_nonneg hk f.2.1 f.2.2 0
  add_left := form_add_left hk 0
  smul_left := form_smul_left hk 0

def core (hk : κ ≠ 0) (hu : TraceInjective v U κ) :
    InnerProductSpace.Core ℂ (State v U κ) where
  toCore := semiCore hk v U
  definite := by
    intro f e
    apply Subtype.ext
    apply hu f.1 f.2.1 f.2.2
    by_contra! h0
    have h := pairing_pos hk f.2.1 f.2.2 h0 0
    change pairing κ f.1 f.1 0 = 0 at e
    rw [e, Complex.zero_re] at h
    exact lt_irrefl _ h

/-- These structures are explicit so they do not change the ambient
function space topology by a global instance. -/
def normed (hk : κ ≠ 0) (hu : TraceInjective v U κ) : NormedAddCommGroup (State v U κ) :=
  letI := core hk hu
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

def preHilbert (hk : κ ≠ 0) (hu : TraceInjective v U κ) :
    letI := normed hk hu
    InnerProductSpace ℂ (State v U κ) :=
  InnerProductSpace.ofCore (core hk hu)

theorem inner_is_pairing (hk : κ ≠ 0) (hu : TraceInjective v U κ)
    (t : ℝ) (f g : State v U κ) :
    letI := normed hk hu
    letI := preHilbert hk hu
    inner ℂ f g = pairing κ f.1 g.1 t :=
  form_conserved 0 t f g

#print axioms snapshot_injective
#print axioms form_conserved
#print axioms form_conj
#print axioms form_add_left
#print axioms form_add_right
#print axioms form_smul_left
#print axioms form_smul_right
#print axioms semiCore
#print axioms core
#print axioms normed
#print axioms preHilbert
#print axioms inner_is_pairing
end ADM.Cone.KG
