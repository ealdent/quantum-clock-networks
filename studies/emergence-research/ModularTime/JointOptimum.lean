import ModularTime.JointBound

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

theorem select {δ ε : ℝ} (k0 : 0 < k) (h : 0 < δ) (l : 0 < ε)
    (g : ∀ z : ℝ, 0 < z → (2*(k:ℝ)+z)^2*(π/2) ≤ (B+C₀ k z)*(δ+z^2*ε)) :
    2*π*(k:ℝ)^2/δ + π/(2*ε) ≤ B + 20*(k:ℝ)^2*(1+4*(k:ℝ)^2*ε/δ)^2 := by
  let z := δ/(2*(k:ℝ)*ε)
  have m : 0 < z := by unfold z;positivity
  have t : (2*(k:ℝ)+z)/z = 1+4*(k:ℝ)^2*ε/δ := by
    unfold z
    field_simp
    ring
  have c := g z m
  rw [C₀,t] at c
  refine le_of_mul_le_mul_right ?_ (show 0 < δ+z^2*ε by positivity)
  apply le_trans _ c
  apply le_of_eq
  unfold z
  field_simp

variable {e q : I → ℝ} {b p : ℝ} {c d : I → ℂ}

omit [DecidableEq I] in
theorem sum_bound (k0 : 0 < k) (v : 0 < B) (a : ∀ i, 0 ≤ e i) (g : ∀ i, e i < B)
    (y : ∑ i, population c i = 1)
    (n : ∑ i, population d i = 1) (f : null e (population d))
    (m : prefixLaw k e c d b) (u : 0 < p) (l : p < 1) (h : b^2 < 1)
    (r : p*B*Ambient.capital e (population d) B ≤ 1) :
    2*π*(k:ℝ)^2/(1-b^2) + π/(2*((1-p)/p)) ≤
      B + 20*(k:ℝ)^2*(1+4*(k:ℝ)^2*((1-p)/p)/(1-b^2))^2 :=
  select k0 (sub_pos.mpr h) (div_pos (sub_pos.mpr l) u)
    (fun _ w => experiment v a g y n f m u r w)

end Joint

end Bandwidth

end ModularTime.Krylov
end
