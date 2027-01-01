import RadialTTSelection

/-! # A complex fundamental pair for the two independent tensor solutions -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

open Flow
variable {c : ℝ} {F : ℂ → ℂ}

variable {x p y q : ℝ → ℂ}

structure History (c k : ℝ) (x p : ℝ → ℂ) : Prop where
  dx : ∀ t, HasDerivAt x (2*p t / (size c t:ℂ)^3) t
  dp : ∀ t, HasDerivAt p (-((size c t:ℂ)*k^2*x t/2)) t

def wedge (x p y q : ℝ → ℂ) (t : ℝ) := x t * q t - p t * y t

theorem History.conserved (s : History c k x p) (g : History c k y q) (t : ℝ) :
    wedge x p y q t = wedge x p y q 0 := by
  have h (u : ℝ) : HasDerivAt (wedge x p y q) 0 u := by
    convert ((s.dx u).mul (g.dp u)).sub ((s.dp u).mul (g.dx u)) using 1
    ring
  exact is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) t 0

abbrev X (c k : ℝ) := position c (profile k)
abbrev P (c k : ℝ) := momentum c (profile k)

theorem history (hc : c ≠ 0) (k : ℝ) : History c k (X c k) (P c k) :=
  ⟨fun t => (canonical_profile hc k t).1,fun t => (canonical_profile hc k t).2⟩

theorem backwards (hc : c ≠ 0) (k : ℝ) : History c k (X c (-k)) (P c (-k)) :=
  ⟨(history hc (-k)).dx,fun t => by
    simpa only [Complex.ofReal_neg,neg_sq] using (history hc (-k)).dp t⟩

theorem fundamental (hc : c ≠ 0) (k t : ℝ) :
    wedge (X c k) (P c k) (X c (-k)) (P c (-k)) t =
      -Complex.I * (k:ℂ)^3 / (hubble c:ℂ)^2 := by
  have e (z : ℂ) : profile k z * deriv (profile (-k)) z -
      deriv (profile k) z * profile (-k) z = -2*(k:ℂ)^3*z^2 := by
    rw [(profile_rate k z).deriv,(profile_rate (-k) z).deriv,profile,profile,
      Complex.ofReal_neg,neg_neg,neg_sq]
    have w : Complex.exp (-(k:ℂ)*z) * Complex.exp (k*z) = 1 := by
      rw [← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
    linear_combination -2*(k:ℂ)^3*z^2 * w
  have n := rate_ne hc
  have u := Complex.ofReal_ne_zero.mpr (size_pos c t).ne'
  calc
    _ = -Complex.I * (size c t:ℂ)^2 / 2 *
        (profile k (path c t) * deriv (profile (-k)) (path c t) -
         deriv (profile k) (path c t) * profile (-k) (path c t)) := by
      unfold wedge X P position momentum
      ring
    _ = _ := by
      rw [e,path,point,div_pow,Complex.I_sq]
      field_simp

#print axioms History.conserved
#print axioms fundamental

end ADM.Quantum.HJ.RadialTT
