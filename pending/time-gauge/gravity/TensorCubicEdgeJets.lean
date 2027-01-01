import TensorCubicEdgeParts

/-! # The triangular trace map from ordinary time derivatives to endpoint terms -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Edge
open Scan
variable {r : ℝ}

def Silent (f : ℝ → ℂ) (r : ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, m < n → iteratedDeriv m f r = 0

variable {g : ℝ → ℂ} {n : ℕ}

theorem Silent.less (h : Silent f r n) {m : ℕ} (hm : m ≤ n) : Silent f r m :=
  fun i hi => h i (hi.trans_le hm)

theorem Silent.slope (h : Silent f r (n+1)) : Silent (deriv f) r n := by
  intro m hm
  rw [← iteratedDeriv_succ']
  exact h _ (Nat.succ_lt_succ hm)

theorem Silent.mul_at (h : Silent f r n) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    iteratedDeriv n (f*g) r = iteratedDeriv n f r * g r := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    obtain ⟨df,xf⟩ := contDiff_infty_iff_deriv.mp hf
    obtain ⟨dg,xg⟩ := contDiff_infty_iff_deriv.mp hg
    have he : deriv (f*g) = deriv f * g + f * deriv g := funext fun x => deriv_mul (df x) (dg x)
    have hn : (n:WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [iteratedDeriv_succ',he,iteratedDeriv_add (f:=deriv f*g) (g:=f*deriv g)
      ((xf.mul hg).contDiffAt.of_le hn) ((hf.mul xg).contDiffAt.of_le hn),
      ih h.slope xf hg,ih (h.less (Nat.le_succ n)) hf xg,h n (Nat.lt_succ_self _),
      zero_mul,add_zero,iteratedDeriv_succ']

theorem Silent.mul (h : Silent f r n) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Silent (f*g) r n := by
  intro i hi
  rw [(h.less hi.le).mul_at hf hg,h _ hi,zero_mul]

def factor (c r : ℝ) := (size c r:ℂ)*Complex.I

theorem D_eq (hf : ContDiff ℝ ∞ f) (c : ℝ) : Scan.D c f = deriv (f * factor c) := by
  have he : f * factor c = fun r => Window.raise c f r * Complex.I := by
    funext r
    simp [factor,Window.raise,mul_assoc]
  have hd : ContDiff ℝ ∞ (Window.raise c f) := hf.mul (size_smooth c)
  rw [he]
  funext r
  exact (((contDiff_infty_iff_deriv.mp hd).1 r).hasDerivAt.mul_const Complex.I).deriv.symm

theorem Silent.leading (h : Silent f r n) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    (Scan.D c)^[n] f r = iteratedDeriv n f r * (factor c r)^n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hg : ContDiff ℝ ∞ (factor c) := (size_smooth c).mul contDiff_const
    rw [Function.iterate_succ_apply,ih (by rw [D_eq hf]; exact (h.mul hf hg).slope)
      (D_smooth hf c),D_eq hf,← iteratedDeriv_succ',h.mul_at hf hg,pow_succ']
    ring

#print axioms Silent.mul_at
#print axioms D_eq
#print axioms Silent.leading

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
