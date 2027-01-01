import EinsteinLoopOrdered

/-! # Finite families of time profiles with uniformly bounded frequency coefficients -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


abbrev Profile := Triad → ℝ → ℂ

inductive Controlled (s t : ℝ) : Profile → Prop
  | one (u : ℝ → ℂ) (h : Bump s t u) (b : Triad → ℂ) (hb : ∀ g, ‖b g‖ ≤ 1) :
      Controlled s t (fun g r => b g * u r)
  | add {u v : Profile} : Controlled s t u → Controlled s t v →
      Controlled s t (fun g r => u g r + v g r)

def step (c : ℝ) (v : ℝ → ℂ) := deriv (raise c v)

variable {s t c : ℝ} {U : Profile}

theorem Controlled.base {u : ℝ → ℂ} (h : Bump s t u) :
    Controlled s t (fun _ => u) := by
  simpa only [one_mul] using Controlled.one u h (fun _ => 1) (fun _ => by simp)

theorem Controlled.bump (h : Controlled s t U) (g : Triad) : Bump s t (U g) := by
  induction h with
  | one u h b _ =>
    refine ⟨contDiff_const.mul h.regular,?_,?_⟩
    · filter_upwards [h.left] with r hr
      simp [hr]
    · filter_upwards [h.right] with r hr
      simp [hr]
  | add _ _ hu hv =>
    refine ⟨hu.regular.add hv.regular,?_,?_⟩
    · filter_upwards [hu.left,hv.left] with r hr hs
      simp [hr,hs]
    · filter_upwards [hu.right,hv.right] with r hr hs
      simp [hr,hs]

theorem Controlled.bounded (h : Controlled s t U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g r, r ∈ uIcc s t → ‖U g r‖ ≤ C := by
  induction h with
  | one u h b hb =>
    obtain ⟨M,hm⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
      h.regular.continuous.continuousOn
    refine ⟨|M|,abs_nonneg _,fun g r hr => ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb g)).trans ((hm r hr).trans (le_abs_self M))
  | add _ _ hu hv =>
    obtain ⟨M,hM,hm⟩ := hu
    obtain ⟨N,hN,hn⟩ := hv
    exact ⟨M+N,add_nonneg hM hN,fun g r hr =>
      (norm_add_le _ _).trans (add_le_add (hm g r hr) (hn g r hr))⟩

theorem Controlled.derivative (h : Controlled s t U) (c : ℝ) :
    Controlled s t (fun g => step c (U g)) := by
  induction h with
  | one u h b hb =>
    have he : (fun g => step c (fun r => b g * u r)) =
        (fun g r => b g * step c u r) := by
      funext g r
      rw [step,show raise c (fun v => b g * u v) = (fun v => b g * raise c u v) from
        funext fun v => mul_assoc _ _ _]
      exact (((contDiff_infty_iff_deriv.mp (h.raise c).regular).1 r).hasDerivAt.const_mul
        (b g)).deriv
    rw [he]
    exact Controlled.one _ (h.raise c).slope _ hb
  | @add u v hu hv h₁ h₂ =>
    have he : (fun g => step c (fun r => u g r + v g r)) =
        (fun g r => step c (u g) r + step c (v g) r) := by
      funext g r
      rw [step,show raise c (fun v' => u g v' + v g v') =
        (fun v' => raise c (u g) v' + raise c (v g) v') from funext fun v' => add_mul _ _ _]
      exact (((contDiff_infty_iff_deriv.mp ((hu.bump g).raise c).regular).1 r).hasDerivAt.add
        ((contDiff_infty_iff_deriv.mp ((hv.bump g).raise c).regular).1 r).hasDerivAt).deriv
    rw [he]
    exact h₁.add h₂

#print axioms Controlled.bump
#print axioms Controlled.bounded
#print axioms Controlled.derivative
end ADM.Quantum.HJ.TensorCubic.Loop
