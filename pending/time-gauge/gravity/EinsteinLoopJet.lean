import EinsteinLoopDyson

/-! # Current derivatives and weighted contact products -/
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


variable {s t c : ℝ} {u v : ℝ → ℂ}

def jet (c : ℝ) (u : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => u
  | n+1 => step c (jet c u n)

theorem step_jet (c : ℝ) (u : ℝ → ℂ) (n : ℕ) :
    jet c (step c u) n = jet c u (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jet,ih]; rfl

theorem jet_bump (h : Bump s t u) (c : ℝ) (n : ℕ) : Bump s t (jet c u n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih.raise c).slope

theorem step_add (hu : Bump s t u) (hv : Bump s t v) (c : ℝ) :
    step c (fun r => u r + v r) = fun r => step c u r + step c v r := by
  funext r
  rw [step,show raise c (fun x => u x + v x) =
    (fun x => raise c u x + raise c v x) from funext fun x => add_mul _ _ _]
  exact (((contDiff_infty_iff_deriv.mp (hu.raise c).regular).1 r).hasDerivAt.add
    ((contDiff_infty_iff_deriv.mp (hv.raise c).regular).1 r).hasDerivAt).deriv

theorem jet_add (hu : Bump s t u) (hv : Bump s t v) (c : ℝ) (n : ℕ) :
    jet c (fun r => u r + v r) n = fun r => jet c u n r + jet c v n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [jet,ih,step_add (jet_bump hu c n) (jet_bump hv c n)]
    rfl

theorem step_scale (hu : Bump s t u) (c : ℝ) (a : ℂ) :
    step c (fun r => a * u r) = fun r => a * step c u r := by
  funext r
  rw [step,show raise c (fun x => a * u x) =
    (fun x => a * raise c u x) from funext fun x => mul_assoc _ _ _]
  exact (((contDiff_infty_iff_deriv.mp (hu.raise c).regular).1 r).hasDerivAt.const_mul a).deriv

theorem jet_scale (hu : Bump s t u) (c : ℝ) (a : ℂ) (n : ℕ) :
    jet c (fun r => a * u r) n = fun r => a * jet c u n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [jet,ih,step_scale (jet_bump hu c n)]
    rfl

theorem step_path (hu : Bump s t u) (hc : c ≠ 0) :
    step c (fun r => path c r * u r) =
      fun r => path c r * step c u r + -Complex.I * u r := by
  funext r
  rw [step,show raise c (fun x => path c x * u x) = (fun x => path c x * raise c u x)
    from funext fun x => mul_assoc _ _ _]
  have hd := (path_rate hc r).mul
    ((contDiff_infty_iff_deriv.mp (hu.raise c).regular).1 r).hasDerivAt
  convert hd.deriv using 1
  dsimp only [step]
  rw [show -Complex.I/(size c r:ℂ) * raise c u r = -Complex.I * u r by
    rw [raise]
    have := Complex.ofReal_ne_zero.mpr (size_pos c r).ne'
    field_simp]
  ring

theorem path_mul (hu : Bump s t u) (hc : c ≠ 0) :
    Bump s t (fun r => path c r * u r) := by
  simpa only [mul_comm _ (path c _)] using hu.mul (path_smooth hc)

theorem bump_scale (hu : Bump s t u) (a : ℂ) : Bump s t (fun r => a * u r) := by
  simpa only [mul_comm _ a] using hu.mul (contDiff_const (c := a))

theorem bump_add (hu : Bump s t u) (hv : Bump s t v) : Bump s t (fun r => u r + v r) :=
  ⟨hu.regular.add hv.regular,by simpa using hu.left.add hv.left,by simpa using hu.right.add hv.right⟩

theorem jet_path (hu : Bump s t u) (hc : c ≠ 0) (n : ℕ) :
    jet c (fun r => path c r * u r) (n+1) = fun r =>
      path c r * jet c u (n+1) r + (-Complex.I * (↑(n+1:ℕ):ℂ)) * jet c u n r := by
  induction n with
  | zero =>
    simp only [jet,step_path hu hc,Nat.zero_add,Nat.cast_one,mul_one]
  | succ n ih =>
    rw [jet,ih,step_add (path_mul (jet_bump hu c (n+1)) hc)
      (bump_scale (jet_bump hu c n) _),step_path (jet_bump hu c (n+1)) hc,
      step_scale (jet_bump hu c n)]
    funext r
    simp only [← show ∀ j, jet c u (j+1) = step c (jet c u j) from fun _ => rfl]
    push_cast
    ring

#print axioms jet_bump
#print axioms step_path
#print axioms jet_path
end ADM.Quantum.HJ.TensorCubic.Loop
