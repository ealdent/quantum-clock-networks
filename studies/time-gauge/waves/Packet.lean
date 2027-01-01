import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.UniformSpace.HeineCantor

/- States of the gravitational waves together with the matter: functions of the
   amplitudes of the waves, whose values are states of the matter. -/
namespace Packet
open Filter Topology MeasureTheory

/-- The amplitudes of n gravitational waves. -/
abbrev Shape (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Continuous functions that vanish for large amplitudes. -/
def space (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Submodule ℂ (Shape n → V) where
  carrier := {f | Continuous f ∧ HasCompactSupport f}
  add_mem' := fun a b => ⟨a.1.add b.1, a.2.add b.2⟩
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, h.2.comp_left (smul_zero c)⟩

/-- The states. -/
def States (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Type _ := space n V

noncomputable instance : AddCommGroup (States n V) := inferInstanceAs (AddCommGroup (space n V))
noncomputable instance : Module ℂ (States n V) := inferInstanceAs (Module ℂ (space n V))
instance : CoeFun (States n V) fun _ => Shape n → V := ⟨fun f => f.1⟩

@[ext] theorem ext {f g : States n V} (h : ∀ x, f x = g x) : f = g := Subtype.ext (funext h)
@[simp] theorem add_at (f g : States n V) (x : Shape n) : (f + g) x = f x + g x := rfl
@[simp] theorem sub_at (f g : States n V) (x : Shape n) : (f - g) x = f x - g x := rfl
@[simp] theorem neg_at (f : States n V) (x : Shape n) : (-f) x = -f x := rfl
@[simp] theorem zero_at (x : Shape n) : (0 : States n V) x = 0 := rfl
@[simp] theorem smul_at (c : ℂ) (f : States n V) (x : Shape n) : (c • f) x = c • f x := rfl

theorem fits (f g : States n V) : Integrable (fun x => inner ℂ (f x) (g x)) := by
  refine Continuous.integrable_of_hasCompactSupport (f.2.1.inner g.2.1) ?_
  refine f.2.2.mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro z
  exact hx (by simp only [z, inner_zero_left])

/-- The usual product of two wave functions. -/
noncomputable def core : InnerProductSpace.Core ℂ (States n V) where
  inner f g := ∫ x, inner ℂ (f x) (g x)
  conj_inner_symm f g := by
    show (starRingEnd ℂ) (∫ x, inner ℂ (g x) (f x)) = ∫ x, inner ℂ (f x) (g x)
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x => inner_conj_symm _ _)
  re_inner_nonneg f := by
    show 0 ≤ RCLike.re (∫ x, inner ℂ (f x) (f x))
    rw [← integral_re (fits f f)]
    exact integral_nonneg fun x => inner_self_nonneg
  add_left f g h := by
    show ∫ x, inner ℂ ((f + g) x) (h x) = (∫ x, inner ℂ (f x) (h x)) + ∫ x, inner ℂ (g x) (h x)
    rw [← integral_add (fits f h) (fits g h)]
    exact integral_congr_ae (Eventually.of_forall fun x => inner_add_left _ _ _)
  smul_left f g c := by
    show ∫ x, inner ℂ ((c • f) x) (g x) = (starRingEnd ℂ) c * ∫ x, inner ℂ (f x) (g x)
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => inner_smul_left _ _ _)
  definite f hf := by
    have h1 : ∫ x, ‖f x‖ ^ 2 = 0 := by
      have h2 : ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← integral_complex_ofReal]
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) hf
        simp only [inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      exact_mod_cast h2
    have c : Continuous fun x => ‖f x‖ ^ 2 := f.2.1.norm.pow 2
    have i : Integrable fun x => ‖f x‖ ^ 2 := by
      refine c.integrable_of_hasCompactSupport (f.2.2.mono fun x hx => ?_)
      rw [Function.mem_support] at hx ⊢
      intro z; exact hx (by simp [z])
    have z := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖) i).mp h1
    have := (c.ae_eq_iff_eq volume continuous_const).mp z
    ext x
    have y : ‖f x‖ ^ 2 = 0 := congrFun this x
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp y)

noncomputable instance : NormedAddCommGroup (States n V) := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℂ (States n V) := InnerProductSpace.ofCore core

theorem inner_is (f g : States n V) : inner ℂ f g = ∫ x, inner ℂ (f x) (g x) := rfl

theorem norm_is (f : States n V) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    rw [← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f, inner_is]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [inner_self_eq_norm_sq_to_K])
  exact_mod_cast h

theorem sq_fits (f : States n V) : Integrable fun x => ‖f x‖ ^ 2 := by
  refine (f.2.1.norm.pow 2).integrable_of_hasCompactSupport (f.2.2.mono fun x hx => ?_)
  rw [Function.mem_support] at hx ⊢
  intro z; exact hx (by simp [z])

/-- The smaller wave function has the smaller norm. -/
theorem norm_mono {f g : States n V} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : ‖f‖ ≤ ‖g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_is, norm_is]
  exact integral_mono (sq_fits f) (sq_fits g) fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2

/-- A wave function that is at most ε and lives on a bounded set is small. -/
theorem norm_small {f : States n V} {C : Set (Shape n)} (hC : IsCompact C) {ε : ℝ} (ε0 : 0 ≤ ε) (h : ∀ x, ‖f x‖ ≤ ε) (z : ∀ x, x ∉ C → f x = 0) :
    ‖f‖ ≤ ε * Real.sqrt (volume.real C) := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_is, mul_pow, Real.sq_sqrt measureReal_nonneg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) (fun x hx => by simp [z x hx])]
  calc ∫ x in C, ‖f x‖ ^ 2 ≤ ∫ _ in C, ε ^ 2 := setIntegral_mono_on (sq_fits f).integrableOn (integrableOn_const hC.measure_lt_top.ne) hC.measurableSet fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2
    _ = ε ^ 2 * volume.real C := by rw [setIntegral_const, smul_eq_mul, mul_comm]

open Classical in
/-- The state with the wave function f, if f is one. -/
noncomputable def pack (f : Shape n → V) : States n V := if h : Continuous f ∧ HasCompactSupport f then ⟨f, h⟩ else 0

theorem pack_at {f : Shape n → V} (h1 : Continuous f) (h2 : HasCompactSupport f) (x : Shape n) : pack f x = f x := by
  rw [pack, dif_pos ⟨h1, h2⟩]

#print axioms core
#print axioms norm_is
#print axioms norm_mono
#print axioms norm_small
end Packet
