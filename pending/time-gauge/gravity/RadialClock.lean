import RadialWitness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Which local fields can fix the lapse and the radial shift?

These are tests on the classical constraint surface of the positive-sign
effective model. The rates are canonical gauge variations, not predictions
in external time. A pair of local labels can fix the two infinitesimal
gauge motions exactly when its rate matrix is invertible.
-/
noncomputable section
namespace Radial.Clock
open Polymer Gradient Real

/-- r and φ rates for lapse n and scaled shift s=bU.
Both rates are read from the canonical momenta components of the gradients. -/
def rates (a : Param) (j : Jet) (n s : ℝ) : ℝ × ℝ :=
  (n * a.g * factor a j + s * j.u,
   n * (a.c * j.T / a.r + a.t * a.g * a.r ^ 2 * j.u * j.w) + s * j.w)

theorem canonical (a : Param) (j : Jet) (N : Lapse) (S : Shift) :
    let X := grad (data a 1 j) j N
    let Y := gradD j S
    rates a j N.n S.s = (X.p + Y.p, X.t + Y.t) := by
  simp [rates, grad, gradD, data, mul_assoc]

def det (a : Param) (j : Jet) : ℝ := a.g * j.w - j.u * (a.c * j.T / a.r)

theorem determinant (a : Param) (j : Jet) :
    (rates a j 1 0).1 * (rates a j 0 1).2 -
    (rates a j 1 0).2 * (rates a j 0 1).1 = det a j := by
  simp only [rates, factor, det]
  ring

/-- This is a local coordinate test, without a claim that either scalar
has a timelike gradient or is globally monotone. -/
theorem labels_iff (a : Param) (j : Jet) :
    (∀ x y : ℝ, ∃ n s, rates a j n s = (x,y)) ↔ det a j ≠ 0 := by
  let R := a.g * factor a j
  let F := a.c * j.T / a.r + a.t * a.g * a.r ^ 2 * j.u * j.w
  have eq : det a j = R * j.w - F * j.u := by
    unfold R F det factor
    ring
  have atRate (n s : ℝ) : rates a j n s = (n * R + s * j.u, n * F + s * j.w) := by
    unfold rates R F
    congr 1
    ring
  constructor
  · intro h zero
    obtain ⟨n,s,h₁⟩ := h 1 0
    obtain ⟨n',s',h₂⟩ := h 0 1
    rw [atRate, Prod.mk.injEq] at h₁ h₂
    have bad : (1 : ℝ) = 0 := by
      calc
        1 = (n * R + s * j.u) * (n' * F + s' * j.w) -
            (n * F + s * j.w) * (n' * R + s' * j.u) := by
              rw [h₁.1, h₁.2, h₂.1, h₂.2]
              ring
        _ = (n * s' - n' * s) * det a j := by rw [eq]; ring
        _ = 0 := by rw [zero, mul_zero]
    exact one_ne_zero bad
  · intro hn x y
    refine ⟨(x * j.w - y * j.u) / det a j, (R * y - F * x) / det a j, ?_⟩
    rw [atRate, Prod.mk.injEq]
    constructor <;> field_simp <;> rw [eq] <;> ring

/-- Both normal variations vanish when the deformation vanishes.
The conclusion does not apply to all phase-space variables. -/
theorem frozen (a : Param) (j : Jet) (ht : 0 < a.t)
    (hc : a.c ^ 2 + a.t * a.g ^ 2 = a.c) (hz : beta a j = 0) :
    (∀ n, rates a j n 0 = (0,0)) ∧ det a j = 0 := by
  have hf : 0 < factor a j := by unfold factor; positivity
  have cz := (mul_eq_zero.mp hz).resolve_right hf.ne'
  rw [cz] at hc
  have gz : a.g = 0 := by simpa [ht.ne'] using hc
  simp [rates, det, cz, gz]

/-- The interval example where the sign matters has a nondegenerate pair
of labels everywhere, including both endpoints. -/
theorem working_labels {x : ℝ} (hx : x ∈ Set.Icc Witness.lo Witness.hi) :
    ∀ y z : ℝ, ∃ n s, rates (Witness.model x) Witness.jet n s = (y,z) := by
  apply (labels_iff _ _).mpr
  change Real.pi / 4 ≤ x ∧ x ≤ Real.pi / 3 at hx
  have hs := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < x by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo
    (show x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  simpa [det, Witness.model, Witness.jet, periodic] using (mul_pos hs hc).ne'

/-! ## An exact patch with vanishing deformation

Set r=1, k=π/2, V identically 1, λ=1, π=0. The field φ can vary across
space. The radial density b>0 and p need not be constant. The labels
(r,φ) lose the lapse. The geometric scalar P=p/b still changes. -/

def critical : Param := periodic 1 1 (Real.pi / 2) 1 0 0

def patch (P w P1 w1 : ℝ) : Jet := ⟨P,0,0,0,w,P1,0,0,w1⟩

theorem solves (P w P1 w1 : ℝ) :
    let j := patch P w P1 w1
    momentum j = 0 ∧ H critical 1 j = 0 ∧ beta critical j = 0 ∧ det critical j = 0 := by
  simp [momentum, H, beta, det, patch, critical, periodic]

/-- Along a normal deformation, δr = δk = δφ = δπ = 0 while
δp/b = -2N and δb/b = PN. This holds for arbitrary lapse gradients. -/
theorem normal_patch (P w P1 w1 : ℝ) (N : Lapse) :
    let j := patch P w P1 w1
    grad (data critical 1 j) j N = ⟨2 * N.n, 0, -P * N.n, 0, 0, 0⟩ := by
  simp [grad, data, lDot, factor, h, Q, patch, critical, periodic]
  repeat' first | constructor | ring1

/-- Rate of P=p/b from the quotient rule, and rate of the scalar φ. -/
def readings (j : Jet) (N : Lapse) (S : Shift) : ℝ × ℝ :=
  let X := grad (data critical 1 j) j N
  let Y := gradD j S
  (-(X.r + Y.r) + j.P * (X.k + Y.k), X.t + Y.t)

theorem patch_rates (P w P1 w1 : ℝ) (N : Lapse) (S : Shift) :
    readings (patch P w P1 w1) N S =
    (-(2 + P ^ 2) * N.n + S.s * P1, S.s * w) := by
  unfold readings
  rw [normal_patch]
  simp only [gradD, patch]
  congr 1 <;> ring

/-- The curvature ratio and the scalar field do determine both gauge
displacements on this patch if φ varies spatially. -/
theorem alternate (P w P1 w1 : ℝ) (hw : w ≠ 0) (x y : ℝ) :
    ∃ n s, readings (patch P w P1 w1) ⟨n,0,0⟩ ⟨s,0⟩ = (x,y) := by
  have hp : 0 < 2 + P ^ 2 := by positivity
  refine ⟨(y / w * P1 - x) / (2 + P ^ 2), y / w, ?_⟩
  rw [patch_rates, Prod.mk.injEq]
  constructor <;> field_simp
  ring

/-- A finite-range normal clock on this patch. -/
def time (P : ℝ) : ℝ := -arctan (P / √2) / √2

theorem in_range (P : ℝ) : -(Real.pi / 2) / √2 < time P ∧ time P < (Real.pi / 2) / √2 := by
  have hs : (0 : ℝ) < √2 := by positivity
  exact ⟨div_lt_div_of_pos_right (neg_lt_neg (arctan_lt_pi_div_two _)) hs,
    div_lt_div_of_pos_right (neg_lt.mp (by simpa using neg_pi_div_two_lt_arctan (P / √2))) hs⟩

theorem clock_rate {P : ℝ → ℝ} {x n : ℝ}
    (h : HasDerivAt P (-(2 + (P x) ^ 2) * n) x) :
    HasDerivAt (fun y => time (P y)) n x := by
  have h₂ : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √2 := by positivity
  convert (((h.div_const (√2 : ℝ)).arctan).neg.div_const (√2 : ℝ)) using 1
  field_simp
  rw [h₂]

#print axioms canonical
#print axioms labels_iff
#print axioms frozen
#print axioms working_labels
#print axioms solves
#print axioms normal_patch
#print axioms patch_rates
#print axioms alternate
#print axioms in_range
#print axioms clock_rate

end Radial.Clock
