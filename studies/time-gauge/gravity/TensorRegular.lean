import HJModeTime
import HJGaussianMoments
import ConeWKBData

/-! # Joint regularity of the normalized tensor wave on a volume branch -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow KG Set
open scoped Real Topology ENat
set_option maxHeartbeats 880000

variable {c k : ℝ} {d : ℂ}

theorem size_c2 (c : ℝ) : ContDiff ℝ 2 (size c) := by
  unfold size
  fun_prop

theorem rhs_smooth {a : ℝ → ℝ} {K : ℝ → ℂ} {n : WithTop ℕ∞}
    (k : ℝ) (ha : ContDiff ℝ n a) (hp : ∀ t, 0 < a t) (hK : ContDiff ℝ n K) :
    ContDiff ℝ n (fun t => Gaussian.rhs (a t) k (K t)) := by
  have ac : ContDiff ℝ n (fun t => (a t : ℂ)) := Complex.ofRealCLM.contDiff.comp ha
  have h := (ac.pow 3).inv (fun t => pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (hp t).ne'))
  exact ((contDiff_const.mul h).mul (hK.pow 2)).sub ((ac.mul contDiff_const).div_const 2)

theorem width_c2 (hc : c ≠ 0) (hd : d.im ≠ 0) (k : ℝ) :
    ContDiff ℝ 2 (width c k d) := by
  have h := width_deriv c k d hc hd
  have hD : Differentiable ℝ (width c k d) := fun t => (h t).differentiableAt
  have e : deriv (width c k d) = fun t =>
      Gaussian.rhs (size c t) k (width c k d t) := funext fun t => (h t).deriv
  have h1 : ContDiff ℝ 1 (width c k d) := by
    rw [contDiff_one_iff_deriv,e]
    exact ⟨hD,(rhs_smooth k ((size_c2 c).of_le (by decide : (0 : WithTop ℕ∞) ≤ 2))
      (size_pos c) (contDiff_zero.mpr hD.continuous)).continuous⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 from rfl, contDiff_succ_iff_deriv,e]
  exact ⟨hD,by simp,rhs_smooth k ((size_c2 c).of_le (by decide)) (size_pos c) h1⟩

theorem gaussian_c2 {a : ℝ → ℝ} {K : ℝ → ℂ} (ha : ContDiff ℝ 2 a)
    (ha0 : ∀ t, 0 < a t) (hK : ContDiff ℝ 2 K) (hp : ∀ t, 0 < (K t).im) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => Gaussian.psi a K p.1 p.2) := by
  have hb : ContDiff ℝ 2 (fun t => (K t).im) := Complex.imCLM.contDiff.comp hK
  have hg : ContDiff ℝ 2 (Gaussian.phase a K) := by
    have h := Gaussian.phase_deriv a K ha.continuous ha0 hK.continuous
    have he : deriv (Gaussian.phase a K) = fun t => (K t).im / (a t)^3 :=
      funext fun t => (h t).deriv
    rw [show (2 : WithTop ℕ∞) = 1+1 from rfl, contDiff_succ_iff_deriv,he]
    exact ⟨fun t => (h t).differentiableAt,by simp,
      (hb.div (ha.pow 3) (fun t => pow_ne_zero 3 (ha0 t).ne')).of_le (by decide)⟩
  have hu : ContDiff ℝ 2 (fun t => Gaussian.amplitude (K t).im) :=
    ((hb.div_const π).sqrt (fun t => (div_pos (hp t) Real.pi_pos).ne')).sqrt
      (fun t => (Real.sqrt_pos.mpr (div_pos (hp t) Real.pi_pos)).ne')
  have hs : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hphase : ContDiff ℝ 2 (fun p : ℝ × ℝ => (Gaussian.phase a K p.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hg.comp contDiff_fst)
  exact (Complex.ofRealCLM.contDiff.comp (hu.comp contDiff_fst)).mul
    (contDiff_const.mul ((((hK.comp contDiff_fst).mul (hs.pow 2)).div_const 2).sub hphase)).cexp

def time (c V : ℝ) := Real.log V / (3*hubble c)

def tensor (c k : ℝ) (d : ℂ) (p : ℝ × ℝ) : ℂ :=
  tensorWave c k d (time c p.1) p.2

theorem along_time (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ 2 f) (c : ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => f (time c p.1,p.2)) positive := by
  have hs : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => time c p.1) positive :=
    (contDiffOn_fst.log (fun p h => (show 0 < p.1 from h).ne')).div_const (3*hubble c)
  exact hf.comp_contDiffOn (hs.prodMk contDiffOn_snd)

theorem tensor_c2 (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) :
    ContDiffOn ℝ 2 (tensor c k d) positive := by
  have h := gaussian_c2 (size_c2 c) (size_pos c)
    (width_c2 hc (right_ne_zero_of_mul hd.ne') k) (width_pos c k d hc hk hd)
  unfold tensor tensorWave
  exact along_time (fun p => Gaussian.psi (size c) (width c k d) p.1 p.2) h c

#print axioms size_c2
#print axioms rhs_smooth
#print axioms width_c2
#print axioms gaussian_c2
#print axioms tensor_c2
end ADM.Cone.Volume.WKB
