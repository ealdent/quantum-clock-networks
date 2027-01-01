import EinsteinKineticVolume

/-! The lapse is 1+t² n(t), with unrestricted spatial dependence
and zero prescribed linear term. Its reciprocal is used only where
positivity follows from openness at the background. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

def lapse (n : ℝ → R) (t : ℝ) : R := 1 + T t ^ 2 * n t
def invLapse (n : ℝ → R) (t : ℝ) : R := recip (lapse n t)
def weight (h : Tensor R) (n : ℝ → R) (t : ℝ) := (g (lift h t)).v * invLapse n t

@[simp] theorem lapse_zero (n : ℝ → R) : lapse n 0 = 1 := by simp [lapse]
@[simp] theorem invLapse_zero (n : ℝ → R) : invLapse n 0 = 1 := by
  have e := recip_mul (a := 1) (by intro x; simp)
  rw [mul_one] at e
  rw [invLapse,lapse_zero,e]
@[simp] theorem weight_zero (h : Tensor R) (n : ℝ → R) : weight h n 0 = 1 := by
  rw [weight,lift_zero,HJ.origin_volume,invLapse_zero,one_mul]

variable {h : Tensor R} {n : ℝ → R} {n' : R}

theorem lapse_jet (hn : JetVariation n n') : JetVariation (lapse n) 0 := by
  simpa [lapse] using (JetVariation.const 1).add (T_square_jet.mul hn)

theorem lapse_positive (hn : JetVariation n n') :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < eval x (lapse n t) :=
  (lapse_jet hn).base.positive (by intro x; simp)

theorem lapse_inverse (hn : JetVariation n n') :
    ∀ᶠ t in 𝓝 (0:ℝ), invLapse n t * lapse n t = 1 :=
  (lapse_positive hn).mono fun _ ht => recip_mul ht

theorem inverse_jet (hn : JetVariation n n') : JetVariation (invLapse n) 0 :=
  recip_jet (lapse_jet hn) (by intro x; simp)

theorem weight_jet (hh : PhysicalTT h) (hn : JetVariation n n') :
    JetVariation (weight h n) 0 := by
  simpa only [zero_mul,mul_zero,zero_add] using (v_jet hh).mul (inverse_jet hn)

theorem avg_T (a : ℝ) (f : R) : avg (T a * f) = a * avg f := by
  rw [← T_scaleR,map_smul,smul_eq_mul]

theorem avg_T_sq (t : ℝ) (f : R) : avg (T t ^ 2 * f) = t^2 * avg f := by
  rw [pow_two,mul_assoc,avg_T,avg_T,pow_two,mul_assoc]

/-- The integrated first derivative vanishes. The density may change by
a divergence, hence pointwise stationarity is unnecessarily restrictive. -/
def Stationary (F : ℝ → R) : Prop := ∃ f, JetVariation F f ∧ avg f = 0

namespace Stationary
variable {F G : ℝ → R}

theorem zero (j : JetVariation F 0) : Stationary F := ⟨0,j,map_zero _⟩

theorem add (hf : Stationary F) (hg : Stationary G) :
    Stationary (fun t => F t + G t) := by
  obtain ⟨f,hf,ef⟩ := hf
  obtain ⟨g,hg,eg⟩ := hg
  exact ⟨_,hf.add hg,by rw [map_add,ef,eg,zero_add]⟩

theorem sub (hf : Stationary F) (hg : Stationary G) :
    Stationary (fun t => F t - G t) := by
  obtain ⟨f,hf,ef⟩ := hf
  obtain ⟨g,hg,eg⟩ := hg
  exact ⟨_,hf.sub hg,by rw [map_sub,ef,eg,sub_zero]⟩

theorem scale (hf : Stationary F) (a : ℝ) : Stationary (fun t => T a * F t) := by
  obtain ⟨f,hf,ef⟩ := hf
  exact ⟨_,(JetVariation.const (T a)).mul hf,by rw [zero_mul,zero_add,avg_T,ef,mul_zero]⟩

theorem weighted (hf : Stationary F) (hh : PhysicalTT h) (hn : JetVariation n n') :
    Stationary (fun t => weight h n t * F t) := by
  obtain ⟨f,hf,ef⟩ := hf
  exact ⟨_,(weight_jet hh hn).mul hf,by rw [zero_mul,zero_add,weight_zero,one_mul,ef]⟩

theorem derivative (hf : Stationary F) :
    HasDerivAt (fun t => avg (F t)) 0 0 := by
  obtain ⟨_,h,e⟩ := hf
  exact e ▸ h.base.average

end Stationary
#print axioms lapse_positive
#print axioms lapse_inverse
#print axioms weight_jet
#print axioms Stationary.weighted
end ADM.Quantum.EinsteinKinetic
