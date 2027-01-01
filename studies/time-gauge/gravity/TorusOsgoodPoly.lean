import TorusAntiWickGlobalOperator
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Polynomial test functions for the actual standard complex Gaussian -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

abbrev CF (κ : Type) := (κ → ℂ) → ℂ

inductive WPoly : CF κ → Prop
| scalar (c : ℂ) : WPoly (fun _ => c)
| direct (i : κ) : WPoly (fun z => z i)
| inverse (i : κ) : WPoly (fun z => conj (z i))
| add {f g : CF κ} : WPoly f → WPoly g → WPoly (fun z => f z + g z)
| mul {f g : CF κ} : WPoly f → WPoly g → WPoly (fun z => f z * g z)

variable {f g : CF κ}

theorem WPoly.sub (hf : WPoly f) (hg : WPoly g) : WPoly (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add ((WPoly.scalar (-1)).mul hg)

theorem WPoly.div (hf : WPoly f) (a : ℂ) : WPoly (fun z => f z / a) := by
  simpa only [div_eq_mul_inv] using hf.mul (WPoly.scalar a⁻¹)

theorem WPoly.star (hf : WPoly f) : WPoly (fun z => conj (f z)) := by
  induction hf with
  | scalar c => exact .scalar _
  | direct i => exact .inverse i
  | inverse i => simpa using WPoly.direct i
  | add _ _ ih ik => simpa only [map_add] using ih.add ik
  | mul _ _ ih ik => simpa only [map_mul] using ih.mul ik

theorem WPoly.mono (μ : Multiset κ) : WPoly (Bargmann.mono μ) := by
  induction μ using Multiset.induction_on with
  | empty => exact .scalar 1
  | cons i μ ih =>
    rw [show Bargmann.mono (i ::ₘ μ) = fun z => z i * Bargmann.mono μ z from
      funext (Bargmann.mono_cons i μ)]
    exact (WPoly.direct i).mul ih

theorem WPoly.continuous (hf : WPoly f) : Continuous f := by
  induction hf with
  | scalar c => exact continuous_const
  | direct i => exact continuous_apply i
  | inverse i => exact continuous_star.comp (continuous_apply i)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

def AllMoments (g : CF κ) : Prop :=
  Continuous g ∧ ∀ μ : Multiset κ, MemLp (fun z => mono μ z * g z) 2 (law κ)

variable [Fintype κ]

theorem WPoly.preserve (hf : WPoly f) (hg : AllMoments g) :
    AllMoments (fun z => f z * g z) := by
  induction hf generalizing g with
  | scalar c =>
    refine ⟨continuous_const.mul hg.1,fun μ => ?_⟩
    simpa only [mul_left_comm c] using (hg.2 μ).const_mul c
  | direct i =>
    refine ⟨(continuous_apply i).mul hg.1,fun μ => ?_⟩
    simpa only [Bargmann.mono_cons,mul_assoc,mul_left_comm] using hg.2 (i ::ₘ μ)
  | inverse i =>
    have hk : Continuous (fun z : κ → ℂ => conj (z i)*g z) :=
      (continuous_star.comp (continuous_apply i)).mul hg.1
    refine ⟨hk,fun μ => (hg.2 (i ::ₘ μ)).of_le
      (((WPoly.mono μ).continuous.mul hk).aestronglyMeasurable) ?_⟩
    filter_upwards with z
    simp only [Bargmann.mono_cons,norm_mul,Complex.norm_conj,mul_assoc,mul_left_comm,le_refl]
  | @add f f' _ _ ih ik =>
    refine ⟨?_,fun μ => ?_⟩
    · simpa only [add_mul] using (ih hg).1.add (ik hg).1
    · simpa only [Pi.add_apply,add_mul,mul_add] using ((ih hg).2 μ).add ((ik hg).2 μ)
  | mul _ _ ih ik => simpa only [mul_assoc] using ih (ik hg)

variable [DecidableEq κ]
open AntiWick.Infinite (factorials coeff_mem)

omit [Fintype κ] in
theorem fact_positive (μ : Multiset κ) : 0 < factorials μ :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (μ.count i)

theorem mono_mem (μ : Multiset κ) : MemLp (mono μ) 2 (law κ) := by
  have hp := fact_positive μ
  refine ((coeff_mem μ).const_mul (Real.sqrt (factorials μ):ℂ)).of_le
    (WPoly.mono μ).continuous.aestronglyMeasurable ?_
  filter_upwards with z
  have hn := Real.sqrt_pos.mpr hp
  simp only [norm_mul,Complex.norm_conj,coeff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
  exact le_of_eq (by field_simp)

theorem WPoly.mem (hf : WPoly f) : MemLp f 2 (law κ) := by
  have h : AllMoments (fun _ : κ → ℂ => 1) :=
    ⟨continuous_const,fun μ => by simpa using mono_mem μ⟩
  simpa [Bargmann.mono_zero] using (hf.preserve h).2 0

theorem WPoly.int (hf : WPoly f) : Integrable f (law κ) := hf.mem.integrable (by simp)

def WPoly.vec (hf : WPoly f) : Lp ℂ 2 (law κ) := hf.mem.toLp _

theorem WPoly.ae (hf : WPoly f) : ∀ᵐ z ∂law κ, hf.vec z = f z := hf.mem.coeFn_toLp

#print axioms WPoly.mem
#print axioms WPoly.vec
end ADM.Quantum.Osgood
