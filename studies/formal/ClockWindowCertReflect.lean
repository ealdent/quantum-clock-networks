import Formal.ClockWindowCertCompact

/-!
Reflect each radius into two opposite time labels with equal shares
of its mass. The imaginary parts cancel. The complex convex hull
automatically merges any coincident labels before compression.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

def liftCos (u : G → ℝ) : G → ℂ := fun g => (u g : ℂ)

def full (ω : G → ℝ) (r : ℝ) :=
  convexHull ℝ (point ω '' Set.Icc (-r) r)

theorem pair (ω : G → ℝ) (t : ℝ) :
    liftCos (curve ω t) = (1/2:ℝ) • point ω t + (1/2:ℝ) • point ω (-t) := by
  funext g
  apply Complex.ext
  · simp only [Pi.add_apply,Pi.smul_apply,liftCos,curve,point,Complex.real_smul,
      Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,rotation,
      Complex.exp_ofReal_mul_I_re,mul_neg,cos_neg]
    ring
  · simp only [Pi.add_apply,Pi.smul_apply,liftCos,curve,point,Complex.real_smul,
      Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,rotation,
      Complex.exp_ofReal_mul_I_im,mul_neg,sin_neg]
    ring

theorem symmetric (f : feasible ω r) : 0 ∈ full ω r := by
  obtain ⟨J,k,z,p,m,_,u,e,y⟩ := eq_pos_convex_span_of_mem_convexHull f
  have h (i : J) : liftCos (z i) ∈ full ω r := by
    obtain ⟨t,b,d⟩ := m (Set.mem_range_self i)
    rw [← d,pair]
    have j : t ∈ Set.Icc (-r) r := ⟨by linarith [b.1,b.2],b.2⟩
    have l : -t ∈ Set.Icc (-r) r := ⟨neg_le_neg b.2,by linarith [j.1]⟩
    exact (convex_convexHull ℝ (point ω '' Set.Icc (-r) r))
      (subset_convexHull ℝ (point ω '' Set.Icc (-r) r) ⟨t,j,rfl⟩)
      (subset_convexHull ℝ (point ω '' Set.Icc (-r) r) ⟨-t,l,rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  have b : ∑ i, p i • liftCos (z i) = 0 := by
    funext g
    have q := congrFun y g
    simp only [sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at q
    simp only [sum_apply,Pi.smul_apply,Pi.zero_apply,Complex.real_smul,liftCos]
    exact_mod_cast q
  rw [← b]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (u i).le) e (fun i _ => h i)

end ClockNetwork.WindowCert
