import TorusGravitonEdge

/-! # Phase transport cancels the entire diagonal frequency term -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open Sample (Hilbert)
open Real (exp)
variable {s c a x t k q p h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N L : ℕ} {i : Site} {y : Hilbert}
  {z : ℂ} {ψ : ℝ → Hilbert}

def loss (z Y : ℂ) := 1 - (conj z * Y).re

def velocity (A B : ℝ) (Y W : ℂ) :=
  -Complex.I * (2 * (A:ℂ) * Y + (B:ℂ) * (1+W))

theorem loss_nonneg (i : Site) (L : ℕ) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ loss z (moment L 1 (unitEntry i y.val)) := by
  rw [loss,← shift_entry]
  exact nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (contraction_residual (shift_norm i L) hy hz)) (by norm_num)

theorem cancel_phase (A B : ℝ) (Y W d : ℂ) (hz : ‖z‖ = 1) :
    conj (velocity A B z (z^2)) * Y + conj z * d =
      ↑(2 * B * z.im) * (conj z * Y - 1) -
        Complex.I * (B:ℂ) * conj z * (W - 2*z*Y + z^2) +
        conj z * (d - velocity A B Y W) := by
  have hu : conj z * z = 1 := by rw [Complex.conj_mul',hz]; norm_num
  have he : (↑(2 * B * z.im):ℂ) = Complex.I * (B:ℂ) * (conj z-z) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  simp only [velocity,map_mul,map_add,map_pow,map_neg,map_one,map_ofNat,Complex.conj_I,
    Complex.conj_ofReal]
  linear_combination (-Complex.I * (B:ℂ) * (Y-z)) * hu

theorem loss_velocity (A B : ℝ) (Y W d : ℂ) (hz : ‖z‖ = 1)
    (hy : 0 ≤ loss z Y) :
    |(conj (velocity A B z (z^2)) * Y + conj z * d).re| ≤
      2*|B| * loss z Y + |B| * ‖W - 2*z*Y + z^2‖ + ‖d - velocity A B Y W‖ := by
  rw [cancel_phase A B Y W d hz,Complex.add_re,Complex.sub_re]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re,abs_mul,abs_sub_comm,
      ← loss,abs_of_nonneg hy,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hi := Complex.abs_im_le_norm z
    rw [hz] at hi
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hi) hy
  · refine (Complex.abs_re_le_norm _).trans ?_
    simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_conj,hz,one_mul,mul_one,le_refl]
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj,hz,one_mul]

theorem loss_deriv {f g : ℝ → ℂ} {A B : ℝ} {d : ℂ}
    (hz : ‖f t‖ = 1) (hy : 0 ≤ loss (f t) (g t)) (W : ℂ)
    (hf : HasDerivAt f (velocity A B (f t) ((f t)^2)) t)
    (hg : HasDerivAt g d t) :
    ∃ u, HasDerivAt (fun r => loss (f r) (g r)) u t ∧
      |u| ≤ 2*|B| * loss (f t) (g t) + |B| * ‖W - 2*f t*g t + (f t)^2‖ +
        ‖d - velocity A B (g t) W‖ := by
  have hd : HasDerivAt (fun r => conj (f r)) (conj (velocity A B (f t) ((f t)^2))) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hf
  refine ⟨_,(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.mul hg)).const_sub 1,?_⟩
  rw [abs_neg]
  exact loss_velocity A B (g t) W d hz hy

#print axioms loss_nonneg
#print axioms cancel_phase
#print axioms loss_velocity
#print axioms loss_deriv

end ADM.Quantum.Osgood.Pair.Edge
