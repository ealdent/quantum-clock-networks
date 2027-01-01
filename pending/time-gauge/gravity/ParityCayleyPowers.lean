import ParityCayleyCommutation
import Mathlib.Tactic.Positivity

/-!
Iteration estimates for commuting unitary steps, and convergence estimates
for a single discrete trajectory on vectors in the first two graph domains.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

def repeated (U : E ≃ₗᵢ[ℂ] E) : ℕ → E ≃ₗᵢ[ℂ] E
  | 0 => LinearIsometryEquiv.refl ℂ E
  | n+1 => (repeated U n).trans U

theorem repeated_apply (U : E ≃ₗᵢ[ℂ] E) (n : ℕ) (x : E) :
    repeated U n x = U^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeated, LinearIsometryEquiv.trans_apply, ih, Function.iterate_succ_apply']

omit [InnerProductSpace ℂ E] in
theorem iter_isometry {f : E → E} (hf : Isometry f) (n : ℕ) : Isometry (f^[n]) := by
  induction n with
  | zero => exact isometry_id
  | succ n ih => rw [Function.iterate_succ']; exact hf.comp ih

omit [InnerProductSpace ℂ E] in
theorem commute_bound {f g : E → E} (hf : Isometry f) (hg : Isometry g)
    (hc : Function.Commute f g) (n : ℕ) (x : E) :
    dist (f^[n] x) (g^[n] x) ≤ n * dist (f x) (g x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    apply (dist_triangle _ (f (g^[n] x)) _).trans
    rw [hf.dist_eq, hc.iterate_right n x, (iter_isometry hg n).dist_eq, Nat.cast_succ]
    linarith

omit [InnerProductSpace ℂ E] in
theorem iterate_le {f : E → E} (hf : Isometry f) (n : ℕ) (x : E) :
    dist (f^[n] x) x ≤ n * dist (f x) x := by
  simpa using commute_bound hf (isometry_id (α := E)) (fun _ => rfl) n x

@[simp] theorem norm_z (b : ℝ) : ‖z b‖ = |b| := by
  simp [z, Complex.norm_real]

namespace Data
variable [CompleteSpace E] (h : Data A P)

theorem change_eq (b : ℝ) {x y : E} (hxy : (x, y) ∈ h.op.graph) :
    h.cayley b x - x = z b • (h.cayley b y + y) := by
  simpa only [z_zero, zero_smul, sub_zero, h.cayley_zero_apply] using h.increment b 0 hxy

theorem change_le (b : ℝ) {x y : E} (hxy : (x, y) ∈ h.op.graph) :
    ‖h.cayley b x - x‖ ≤ |b| * (2 * ‖y‖) := by
  simpa only [z_zero, zero_smul, sub_zero, h.cayley_zero_apply, dist_eq_norm] using
    h.increment_bound b 0 hxy

theorem linear_error (b : ℝ) {x y : E} (hxy : (x,y) ∈ h.op.graph) (n : ℕ) :
    ‖(h.cayley b)^[n] x - x - (2 * (n : ℂ) * z b) • y‖ ≤
    (n:ℝ)^2 * |b| * ‖h.cayley b y - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let U := h.cayley b
    let r := U^[n] x - x - (2 * (n:ℂ) * z b) • y
    have he : U^[n+1] x - x - (2 * ((n+1 : ℕ) : ℂ) * z b) • y =
        U r + ((2 * (n:ℂ) + 1) * z b) • (U y-y) := by
      unfold r
      rw [Function.iterate_succ_apply', map_sub, map_sub, map_smul, Nat.cast_succ,
        show U x = z b • (U y + y) + x from sub_eq_iff_eq_add.mp (h.change_eq b hxy)]
      module
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have hn : ‖(2*(n:ℂ)+1)‖ = 2*(n:ℝ)+1 := by
      rw [show (2*(n:ℂ)+1) = ((2*(n:ℝ)+1:ℝ):ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [U.norm_map, norm_smul, norm_mul, hn, norm_z, Nat.cast_succ]
    apply (add_le_add_right ih _).trans
    apply le_of_eq
    unfold U
    ring

theorem quadratic_error (b : ℝ) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) (n : ℕ) :
    ‖(h.cayley b)^[n] x - x - (2 * (n : ℂ) * z b) • y‖ ≤
    2 * ((n:ℝ) * b)^2 * ‖w‖ := by
  apply (h.linear_error b hxy n).trans
  apply (mul_le_mul_of_nonneg_left (h.change_le b hyw) (by positivity :
    0 ≤ (n:ℝ)^2 * |b|)).trans
  apply le_of_eq
  rw [mul_pow, ← sq_abs b]
  ring

end Data
#print axioms Data.quadratic_error
end ParityCayley
