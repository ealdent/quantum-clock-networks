import TorusDefectEvolution

/-! # Bounded probes separate the escaping momentum without domain assumptions -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (Space)
open AntiWick.Infinite.Occupation (fock_mass)
open AntiWick.Infinite.Packet.Charge (eventually_probability)

def exponential (θ y : ℝ) : ℂ := conj (Complex.exp ((↑(θ*y):ℂ) * Complex.I))

theorem exponential_norm (θ y : ℝ) : ‖exponential θ y‖ = 1 := by
  rw [exponential,RCLike.norm_conj,Complex.norm_exp_ofReal_mul_I]

theorem exponential_cont (θ : ℝ) : Continuous (exponential θ) := by
  unfold exponential
  fun_prop

theorem exponential_separates {x y : ℝ} (he : ∀ θ, exponential θ x = exponential θ y) : x = y := by
  by_contra hn
  let t := Real.pi / (x-y)
  have h1 := (starRingEnd ℂ).injective (he t)
  have h2 : Complex.exp (↑(t*x)*Complex.I)*conj (Complex.exp (↑(t*y)*Complex.I)) = -1 := by
    rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
      mul_neg,← sub_eq_add_neg,← sub_mul,← Complex.ofReal_sub,← mul_sub,
      show t * (x-y) = Real.pi from div_mul_cancel₀ _ (sub_ne_zero.mpr hn),Complex.exp_pi_mul_I]
  rw [h1,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I] at h2
  norm_num at h2

theorem probe_val (S : Finset Site) (j : I) (θ h : ℝ) (x : ↥neutral) (μ : AllOcc) :
    (probe S j θ h x).val μ = exponential θ (outside S j (h,μ)) * x.val μ := by
  change phase _ _ μ * _ = _
  simp only [phase,character,exponential,outside,mul_assoc]

#print axioms exponential_norm
#print axioms exponential_separates
#print axioms probe_val

end ADM.Quantum.TorusAtlas.Clip.Defect
