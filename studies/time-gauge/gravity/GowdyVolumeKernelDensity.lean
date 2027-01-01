import GowdyVolumeKernelWindow

/-! # The off-diagonal data give the entire volume law -/
noncomputable section
namespace ADM.Gowdy.VolumeKernel
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeProp VolumeGraph VolumeSharp VolumeGram
open scoped InnerProductSpace ComplexConjugate
variable {D h a b s p q : ℝ}

open VolumeLimit VolumeGramLaw
variable {F : ℕ → Plane → ℝ} {f : Plane → ℝ} {G : ℕ → Kernel} {g : Kernel}

theorem Window.integral (hw : Window f g) (t l r : ℝ) :
    f (t,r) - f (t,l) = ∫ c in l..r, density (g t) t c := by
  rcases le_total l r with h|h
  · rw [intervalIntegral.integral_of_le h,hw t l r h]
  · rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le h,
      ← hw t r l h,neg_sub]

theorem Admissible.density_cont (hg : Admissible D g) (t : ℝ) :
    Continuous (density (g t) t) :=
  by
    have hd := density_continuous (hg.regular t)
    have hs : Continuous (fun x : ℝ => (t,x)) := continuous_const.prodMk continuous_id
    have hz := hd.comp hs
    simp only [Function.comp_def] at hz
    exact hz

theorem Window.derivative (hw : Window f g) (hg : Admissible D g) (t c : ℝ) :
    HasDerivAt (fun x => f (t,x)) (density (g t) t c) c := by
  have hc := hg.density_cont t
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 c)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine (hd.add_const (f (t,0))).congr_of_eventuallyEq ?_
  filter_upwards with y
  rw [← hw.integral,sub_add_cancel]

theorem Window.nonnegative (hw : Window f g) (hg : Admissible D g) (t : ℝ)
    (hf : Distribution (fun x => f (t,x))) (c : ℝ) : 0 ≤ density (g t) t c := by
  rw [← (hw.derivative hg t c).deriv]
  exact hf.mono.deriv_nonneg

theorem Window.integrable (hw : Window f g) (hg : Admissible D g) (t : ℝ)
    (hf : Distribution (fun x => f (t,x))) : Integrable (density (g t) t) := by
  refine integrable_of_intervalIntegral_norm_tendsto (1-0 : ℝ)
    (a := fun x : ℝ => -x) (b := id) (l := atTop)
    (fun x => (hg.density_cont t).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot tendsto_id ?_
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (hw.nonnegative hg t hf _),← hw.integral]
  exact hf.top.sub (hf.bot.comp tendsto_neg_atTop_atBot)

theorem Window.normalized (hw : Window f g) (hg : Admissible D g) (t : ℝ)
    (hf : Distribution (fun x => f (t,x))) :
    (∫ c, density (g t) t c) = 1 := by
  simpa using integral_of_hasDerivAt_of_tendsto (hw.derivative hg t)
    (hw.integrable hg t hf) hf.bot hf.top

theorem Window.below (hw : Window f g) (hg : Admissible D g) (t : ℝ)
    (hf : Distribution (fun x => f (t,x))) (c : ℝ) :
    (∫ x in Iic c, density (g t) t x) = f (t,c) := by
  simpa using integral_Iic_of_hasDerivAt_of_tendsto
    (hf.cont.continuousAt (x := c)).continuousWithinAt
    (fun x _ => hw.derivative hg t x) (hw.integrable hg t hf).integrableOn hf.bot

#print axioms Window.integral
#print axioms Admissible.density_cont
#print axioms Window.derivative
#print axioms Window.nonnegative
#print axioms Window.integrable
#print axioms Window.normalized
#print axioms Window.below

end ADM.Gowdy.VolumeKernel
