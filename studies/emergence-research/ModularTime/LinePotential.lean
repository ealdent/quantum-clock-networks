import ModularTime.LineMotion

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weighting the error more heavily with more tests left pays for
both cross terms through the sum of the two ideal squared losses. -/
theorem quadratic {d e u r v a b N k ε : ℝ}
    (hN : 0 ≤ N) (hk : 0 ≤ k) (kl : k ≤ N) (hr : 0 ≤ r) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (gap : d ≤ e + 2 * ε^2 + u * ε + r * (ε * b))
    (step : v^2 ≤ r^2 - u^2 + ε^2 + 2 * (r * (ε * a))) :
    2*N*d + (N+k)*v^2 ≤ 2*N*e + (N+(k+1))*r^2 + 7*N*ε^2 +
      N^2*ε^2*(8*a^2+2*b^2) := by
  have l : N+k ≤ 2*N := by linarith
  have m := mul_le_mul_of_nonneg_right l (show 0 ≤ ε^2 + 2*(r*(ε*a)) by positivity)
  linarith only [mul_le_mul_of_nonneg_left gap (show 0 ≤ 2*N by positivity),
    mul_le_mul_of_nonneg_left step (show 0 ≤ N+k by positivity),m,
    mul_nonneg hk (sq_nonneg u),mul_nonneg hN (sq_nonneg (u-ε)),
    sq_nonneg (r-4*N*ε*a),sq_nonneg (r-2*N*ε*b)]

def cost (N k ε : ℝ) (x y z : H) :=
  2*N*|⟪x-y,z⟫_ℝ| + (N+k)*‖x-y‖^2 +
  N^2*ε^2*(8*‖y‖^2-2*‖z‖^2)

namespace Close
variable {S : Set H} {ε : ℝ} {P B : Test H} (c : Close S ε P B)
include c

theorem point {N k : ℝ} (hN : 0 ≤ N) (hk : 0 ≤ k) (kl : k ≤ N) (hε : 0 ≤ ε)
    (x : H) {y z : H} (s : y ∈ S) (a : ‖y‖ ≤ 1) (t : z ∈ S) (b : ‖z‖ ≤ 1) :
    cost N k ε (P.op x) (B.op y) z ≤ cost N (k+1) ε x y (B.op z) + 7*N*ε^2 := by
  have e := c.amplitude hε (x-y) s a t b
  have f := c.distance (x-y) s a
  rw [sub_add_cancel] at e f
  have k := quadratic hN hk kl (norm_nonneg _) (norm_nonneg _) hε e f
  unfold cost
  linarith only [k,congrArg (fun p => N^2*ε^2*p) (B.energy y),
    congrArg (fun p => N^2*ε^2*p) (B.energy z)]

end Close

end ModularTime.HiddenLine

