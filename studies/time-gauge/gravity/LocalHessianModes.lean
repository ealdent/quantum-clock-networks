import LocalHessianCover

/-! # Standing Fourier modes with an arbitrary lattice direction and phase

The two inputs share a fixed real polarization in all metric and scalar
components. This excludes independent polarizations for sine and cosine,
which are needed for a circularly polarized mode. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
open scoped ContDiff

abbrev Lattice := I → ℤ

def phase (p : Lattice) (x : Point) := ∑ i, (p i : ℝ) * x i

theorem phase_axis (p : Lattice) (x : Point) (i : I) (t : ℝ) :
    phase p (x + t • axis i) = phase p x + (p i:ℝ) * t := by
  simp [phase,axis,mul_add,Finset.sum_add_distrib,mul_ite]

theorem phase_smul (p : Lattice) (x : Point) (r : ℝ) :
    phase p (r • x) = r * phase p x := by
  simp only [phase,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem phase_smooth (p : Lattice) (r : ℝ) :
    ContDiff ℝ ∞ (fun x => phase p x + r) :=
  (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)).add contDiff_const

def sine (p : Lattice) (r : ℝ) : R :=
  ⟨fun x => Real.sin (phase p x + r),(phase_smooth p r).sin,by
    intro i x
    simp only [phase_axis,add_right_comm (phase p x) _ r,Real.sin_add_int_mul_two_pi]⟩

def cosine (p : Lattice) (r : ℝ) : R :=
  ⟨fun x => Real.cos (phase p x + r),(phase_smooth p r).cos,by
    intro i x
    simp only [phase_axis,add_right_comm (phase p x) _ r,Real.cos_add_int_mul_two_pi]⟩

theorem sine_eval (p : Lattice) (r : ℝ) (x : Point) :
    eval x (sine p r) = Real.sin (phase p x + r) := rfl

theorem cosine_eval (p : Lattice) (r : ℝ) (x : Point) :
    eval x (cosine p r) = Real.cos (phase p x + r) := rfl

theorem quarter {p : Lattice} (hp : p ≠ 0) :
    ∃ b : Point, ∀ r k, pull k b (sine p r) = pull k 0 (cosine p r) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  have h : (p i:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  refine ⟨(Real.pi/2/(p i:ℝ)) • axis i,fun r k => ?_⟩
  apply eval_ext
  intro x
  rw [pull_eval,pull_eval,sine_eval,cosine_eval,phase_axis,mul_div_cancel₀ _ h,
    add_right_comm,Real.sin_add_pi_div_two,add_zero]

def S (p : Lattice) (r : ℝ) (k : ℕ) := pull k 0 (sine p r)
def C (p : Lattice) (r : ℝ) (k : ℕ) := pull k 0 (cosine p r)

theorem S_eval (p : Lattice) (r : ℝ) (k : ℕ) (x : Point) :
    eval x (S p r k) = Real.sin ((k:ℝ) * phase p x + r) := by
  rw [S,pull_eval,sine_eval,add_zero,phase_smul]

theorem C_eval (p : Lattice) (r : ℝ) (k : ℕ) (x : Point) :
    eval x (C p r k) = Real.cos ((k:ℝ) * phase p x + r) := by
  rw [C,pull_eval,cosine_eval,add_zero,phase_smul]

private theorem phase_line (p : Lattice) (r : ℝ) (i : I) (x : Point) :
    HasDerivAt (fun t : ℝ => phase p (x+t • axis i) + r) (p i:ℝ) 0 := by
  simpa only [phase_axis,mul_one] using
    ((((hasDerivAt_id' (0:ℝ)).const_mul (p i:ℝ)).const_add (phase p x)).add_const r)

theorem dS (p : Lattice) (r : ℝ) (k : ℕ) (i : I) :
    chart.d i (S p r k) = ((k:ℝ) * (p i:ℝ)) • C p r k := by
  have h : chart.d i (sine p r) = (p i:ℝ) • cosine p r := by
    apply eval_ext
    intro x
    have e := (hasDerivAt_axis i (sine p r) x 0).unique (phase_line p r i x).sin
    simp only [zero_smul,add_zero] at e
    rw [e,map_smul,smul_eq_mul,mul_comm,cosine_eval]
  rw [S,C,pull_d,h,map_smul,smul_smul]

theorem dC (p : Lattice) (r : ℝ) (k : ℕ) (i : I) :
    chart.d i (C p r k) = (-((k:ℝ) * (p i:ℝ))) • S p r k := by
  have h : chart.d i (cosine p r) = -(p i:ℝ) • sine p r := by
    apply eval_ext
    intro x
    have e := (hasDerivAt_axis i (cosine p r) x 0).unique (phase_line p r i x).cos
    simp only [zero_smul,add_zero] at e
    rw [e,map_smul,smul_eq_mul,neg_mul,mul_comm,neg_mul,sine_eval]
  rw [S,C,pull_d,h,map_smul,smul_smul,mul_neg]

def profile (A : J → ℝ) (f : R) : Fields J := fun j => A j • f

#print axioms quarter
#print axioms dS
#print axioms dC
end ADM.Quantum.LocalHessian
