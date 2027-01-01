import GowdyBackHamiltonian
import GowdyBackLocal

/-! # Finite-mode quantum Gowdy reconstruction

This file connects the derivative of the spatial mean of the metric
primitive to the Hamiltonian that generates the Heisenberg equations.
The contrast theorem distinguishes all positive areal times modulo
additive scalars, on the polynomial constraint kernel.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

namespace Frame
variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A]

variable (B : Frame ι) (q p : ι → A)

theorem energy_continuous (L : A →ₗ[ℝ] ℝ) :
    ContinuousOn (fun u => L (B.energyAt q p u)) (Ioi 0) := by
  let F := fun z => L ((B.packet q p).rate z)
  have hc : Continuous (fun z : (Ioi (0:ℝ)) × ℝ => F (z.1,z.2)) := by
    exact ((B.packet q p).rate_cont L).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => z.1.2)
  rw [continuousOn_iff_continuous_restrict]
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u : Ioi (0:ℝ) => fun x => F (u,x)) (μ := volume) hc 0 period
  exact h.congr fun u => B.energy_integral q p L u.2

theorem mean_derivative (L : A →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => L ((B.packet q p).meanChange u))
      (period⁻¹ * L (B.energyAt q p t)) t := by
  have hc := B.energy_continuous q p L
  have hi : IntervalIntegrable (fun u => L (B.energyAt q p u)) volume 1 t :=
    (hc.mono (fun _ hu => time_pos zero_lt_one ht hu)).intervalIntegrable
  have hd := (intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hc.continuousAt (lt_mem_nhds ht))).const_mul period⁻¹
  exact hd.congr_of_eventuallyEq (Eventually.mono (lt_mem_nhds ht)
    fun _ hu => B.mean_energy q p L hu)

#print axioms mean_derivative
end Frame

namespace Polynomial
variable {α : Type*} [Fintype α] (K : Cutoff α)

theorem position_evolution (i : Index α) (L : Op (Index α) →ₗ[ℝ] ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => L (K.frame.position q p u i))
      (L (ad (Complex.I • K.frame.energyAt q p t) (K.frame.position q p t i))) t := by
  rw [heisenberg_q _ ht]
  exact position_deriv _ _ _ ht

theorem momentum_evolution (i : Index α) (L : Op (Index α) →ₗ[ℝ] ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => L (K.frame.momentum q p u i))
      (L (ad (Complex.I • K.frame.energyAt q p t) (K.frame.momentum q p t i))) t := by
  have e : (K.frame.weight i)^2 = (K.frame.freq i:ℝ)^2 := by
    rcases i with _|⟨i,b⟩
    · simp [Cutoff.frame,Cutoff.freq,Cutoff.weight]
    · cases b <;> simp [Cutoff.frame,Cutoff.freq,Cutoff.weight]
  rw [heisenberg_p _ ht,e]
  exact momentum_deriv _ _ _ ht

theorem mean_separates [Nonempty α] {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hne : s ≠ t) (c : ℂ) :
    meanObservable K.frame hs ⟨1,one_physical K.frame⟩ -
      meanObservable K.frame ht ⟨1,one_physical K.frame⟩ ≠
        c • (⟨1,one_physical K.frame⟩ : physical K.frame) := by
  obtain ⟨i⟩ := ‹Nonempty α›
  have h : K.frame.weight (some (i,true)) ≠ 0 := by
    change (K.k i:ℝ) ≠ 0
    exact_mod_cast (K.pos i).ne'
  exact distinguish _ ⟨_,h⟩ hs ht hne c

#print axioms position_evolution
#print axioms momentum_evolution
#print axioms mean_separates
end Polynomial
end ADM.Gowdy.Back
