import ModularTime.UniformTrial

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

theorem choose_uniform {δ ε : ℝ} (k0 : 0 < k) (h : 0 < δ) (l : 0 < ε)
    (g : ∀ z : ℝ, 0 ≤ z → (2*(k:ℝ)+z)^2*(π/2) ≤ (B+fee k)*(δ+z^2*ε)) :
    2*π*(k:ℝ)^2/δ + π/(2*ε) ≤ B + 80*(k:ℝ)^2 := by
  let z := δ/(2*(k:ℝ)*ε)
  have m : 0 < z := by unfold z;positivity
  refine le_of_mul_le_mul_right ?_ (show 0 < δ+z^2*ε by positivity)
  apply le_trans _ (g z m.le)
  apply le_of_eq
  unfold z
  field_simp

variable {e q : I → ℝ} {b p : ℝ} {c d : I → ℂ}

omit [DecidableEq I] in
/-- A uniform additive error, even if one of the two costs dominates. -/
theorem uniform_price (k0 : 0 < k) (v : 0 < B) (a : ∀ i, 0 ≤ e i) (g : ∀ i, e i < B)
    (y : ∑ i, population c i = 1)
    (n : ∑ i, population d i = 1) (f : null e (population d))
    (m : prefixLaw k e c d b) (u : 0 < p) (l : p < 1) (h : b^2 < 1)
    (r : p*B*Ambient.capital e (population d) B ≤ 1) :
    2*π*(k:ℝ)^2/(1-b^2) + π/(2*((1-p)/p)) ≤ B + 80*(k:ℝ)^2 :=
  choose_uniform k0 (sub_pos.mpr h) (div_pos (sub_pos.mpr l) u) (fun z w =>
    dual v g (fun _ => sq_nonneg _) n f (permits m y) u r (by unfold fee;positivity)
      (deg_blend k B z) (blend_zero v z k0) (fun i => uniform_law (a i) (g i) w k0))

end Joint

end Bandwidth

end ModularTime.Krylov
end
