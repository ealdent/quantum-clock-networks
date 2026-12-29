import Arises
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- All conditions can hold together, with a rest that changes in any way that a law without a preferred time allows. -/
namespace Possible
open Overlap Division Built Arises

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

/-- Two readings of this clock overlap by this much if their times differ by `x`. -/
noncomputable def f (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

theorem f_pos (x : ℝ) : 0 < f x := by unfold f; positivity

/-- The states of the universe are all functions of a number with values in the states of the rest. After the answer yes to the question `r`, the function is `f (s - r) • Ψ r`. -/
noncomputable def dial : Dial ℂ ℝ (ℝ → S) S where
  put r := { toFun := fun u s => (f (s - r) : ℂ) • u, map_add' := fun u v => by ext s; simp, map_smul' := fun a u => by ext s; simp [smul_comm a] }
  get r := LinearMap.proj r
  ov r r' := (f (r - r') : ℂ)
  meet r r' u := by simp
  real r := by simpa using (f_pos (r - r)).ne'

/-- The change of the universe: the rest changes by `w x` and all times get later by `x`. -/
def move (w : Multiplicative ℝ →* (S ≃ₗ[ℂ] S)) (x : ℝ) : (ℝ → S) ≃ₗ[ℂ] (ℝ → S) where
  toFun Ψ s := w (.ofAdd x) (Ψ (s - x))
  invFun Ψ s := w (.ofAdd (-x)) (Ψ (s + x))
  map_add' Ψ Φ := by ext s; simp
  map_smul' a Ψ := by ext s; simp
  left_inv Ψ := by ext s; simp only [add_sub_cancel_right]; rw [← LinearEquiv.mul_apply, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]; rfl
  right_inv Ψ := by ext s; simp only [sub_add_cancel]; rw [← LinearEquiv.mul_apply, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]; rfl

theorem f_even (x : ℝ) : f (-x) = f x := by simp [f]

theorem f_fall : StrictAntiOn (fun x => f x * f x) (Set.Icc 0 1) := fun x hx y hy l => by
  have : f y < f x := by unfold f; exact inv_strictAnti₀ (by positivity) (by nlinarith [hx.1])
  exact mul_self_lt_mul_self (f_pos _).le this

theorem fits : ∃ m d, Ruler.Fits (fun r r' : ℝ => f (r - r') * f (r - r')) m d (fun r => r) := by
  refine Ruler.clocks (f := fun x => f x * f x) (fun x => by simp only [f_even]) one_pos f_fall ?_ (M := 1 / 4) (by norm_num [f]) (fun x hx => ?_) Function.surjective_id
  · have : Continuous f := by unfold f; exact Continuous.inv₀ (by fun_prop) fun x => by positivity
    exact (this.mul this).continuousAt
  · have : f x ≤ 1 / 2 := by unfold f; rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
    nlinarith [f_pos x]

/-- **The conditions are met,** for every law `w` of the rest. The states of the universe that do not change are exactly the histories `s ↦ w s u`. -/
theorem possible [Nontrivial S] (w : Multiplicative ℝ →* (S ≃ₗ[ℂ] S)) :
    Questions (dial (S := S)).reads ∧ Chance (fun x => (x : ℂ)) (dial (S := S)).reads (fun r r' => f (r - r') * f (r - r')) ∧ (∀ x, Takes (dial (S := S)).reads (move w x) (· + x)) ∧
      ∀ Ψ : ℝ → S, (∀ x, move w x Ψ = Ψ) ↔ ∃ u, Ψ = fun s => w (.ofAdd s) u := by
  have nz : ∀ x, (f x : ℂ) ≠ 0 := fun x => by exact_mod_cast (f_pos x).ne'
  have f0 : f 0 = 1 := by norm_num [f]
  have rd : ∀ r (Ψ : ℝ → S) s, (dial (S := S)).reads r Ψ s = (f (s - r) : ℂ) • Ψ r := fun r Ψ s => rfl
  have chance : Chance (fun x => (x : ℂ)) (dial (S := S)).reads (fun r r' => f (r - r') * f (r - r')) := fun r r' => by
    ext Ψ s
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, rd, smul_smul]
    rw [show f (r' - r) = f (r - r') by rw [← f_even, neg_sub]]
    congr 1; push_cast; ring
  have some : ∀ r, (dial (S := S)).reads r ≠ 0 := fun r e => by
    obtain ⟨u, hu⟩ := exists_ne (0 : S)
    have := congrFun (LinearMap.congr_fun e fun _ => u) r
    rw [rd, sub_self, f0] at this
    exact hu (by simpa using this)
  refine ⟨⟨fun r => ?_, some, loops_of_dial _, fun r r' => .single ?_⟩, chance, fun x r Ψ => ?_, fun Ψ => ⟨fun h => ⟨Ψ 0, ?_⟩, ?_⟩⟩
  · ext Ψ s; simp only [LinearMap.comp_apply, rd, sub_self, f0]; simp
  · unfold Meet; rw [chance r r']
    exact smul_ne_zero (by push_cast; exact mul_ne_zero (nz _) (nz _)) (some r)
  · ext s
    change w (.ofAdd x) ((f (s - x - r) : ℂ) • Ψ r) = (f (s - (r + x)) : ℂ) • w (.ofAdd x) (Ψ (r + x - x))
    rw [map_smul, add_sub_cancel_right, show s - x - r = s - (r + x) by ring]
  · ext s
    have := congrFun (h s) s
    change w (.ofAdd s) (Ψ (s - s)) = Ψ s at this
    rw [← this, sub_self]
  · rintro ⟨u, rfl⟩ x
    ext s
    change w (.ofAdd x) (w (.ofAdd (s - x)) u) = _
    rw [← LinearEquiv.mul_apply, ← map_mul, ← ofAdd_add, add_sub_cancel]

#print axioms fits
#print axioms possible
end Possible
