import Formal.ClockLagMomentKernel

/-!
Geometrically spaced nodes and a compensating diagonal factor yield an exact finite moment identity for every column of the kernel.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagMoment
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
open scoped Real Matrix
variable {N i j e a b k m n : ℕ} {h u δ p t x : ℝ} {S : Set ℝ}
open PortPoly (Witness)
open PortCut (Ordered changes candidates)

def exponent (N i : ℕ) := (2*N-i)*i
def node (N : ℕ) (h δ : ℝ) (j : Keys N) := δ * h^(2*(N-j.val))

theorem powers (a : i ≤ N) (b : j ≤ N) :
    j^2 + 2*(N-j)*i = exponent N i + distance i j := by
  unfold exponent distance
  rcases le_total i j with r|r
  · rw [Nat.sub_eq_zero_of_le r]
    zify [a,b,r,show i ≤ 2*N by omega]
    ring
  rw [Nat.sub_eq_zero_of_le r]
  zify [a,b,r,show i ≤ 2*N by omega]
  ring

theorem rescale (h δ : ℝ) (i j : Keys N) :
    h^j.val^2 * (node N h δ j)^i.val =
      (δ^i.val * h^exponent N i) * kernel N h i j := by
  change _ = _ * h^distance i.val j.val
  rw [node,mul_pow,← pow_mul,mul_assoc (δ^i.val),← pow_add,
    ← powers (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),pow_add]
  ring

theorem moments (v : Keys N → ℝ) (h δ : ℝ) (i : Keys N) :
    (∑ j : Keys N, h^j.val^2 * solve h v j * (node N h δ j)^i.val) =
      δ^i.val * h^exponent N i * (kernel N h).det * v i := by
  calc
    _ = ∑ j : Keys N, δ^i.val * h^exponent N i * (kernel N h i j * solve h v j) := by
      refine sum_congr rfl (fun j _ => ?_)
      rw [mul_right_comm,rescale,mul_assoc]
    _ = _ := by rw [← Finset.mul_sum,equation];ring

theorem values (h₁ : 0 < h) (h₂ : h < 1) (d : 0 < δ) (j : Keys N) :
    0 < node N h δ j ∧ node N h δ j ≤ δ := by
  exact ⟨mul_pos d (pow_pos h₁ _),mul_le_of_le_one_right d.le
    (pow_le_one₀ h₁.le h₂.le)⟩

end ClockNetwork.LagMoment
