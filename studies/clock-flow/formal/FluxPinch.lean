import ClockFlow.FluxProduct

/-! Discard coherences outside the two-label exchange blocks
by a finite mixture of common local phases. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset PhaseOrbit
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I]

def pinch (W : Double I) : Double I :=
  Matrix.of fun u v => if v = u ∨ v = u.swap then W u v else 0

omit [DecidableEq I] in
theorem character (u v : I × I) :
    Static.Aligned u.1 v.1 v.2 u.2 ↔ v = u ∨ v = u.swap := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  change ((a=c ∧ d=b) ∨ (a=d ∧ c=b)) ↔ _
  simp only [Prod.swap_prod_mk,Prod.mk.injEq]
  grind

omit [DecidableEq I] in
theorem apply_wave (x y : I → ℂ) (u v : I × I) (t : Signs I) :
    product (wave t x) (wave t y) u v =
      product x y u v * factor t (u.1,v.1) (v.2,u.2) := by
  simp only [product,wave,of_apply,factor,char,map_mul,starRingEnd_apply,star_star]
  ring

variable [Fintype I]

theorem vanish (u v : I × I) (h : ¬ (v = u ∨ v = u.swap)) :
    ∑ t : Signs I, factor t (u.1,v.1) (v.2,u.2) = 0 := by
  obtain ⟨i,b⟩ := changed _ _ _ _ (mt (character u v).mp h)
  let e : Signs I ≃ Signs I :=
    ⟨Cube.flip i,Cube.flip i,Cube.flip_flip i,Cube.flip_flip i⟩
  let f (t : Signs I) := factor t (u.1,v.1) (v.2,u.2)
  have q : (∑ t, f t) = ∑ t, -f t := by
    apply Fintype.sum_equiv e
    intro t
    exact (neg_neg (f t)).symm.trans (congrArg Neg.neg (b t).symm)
  rw [sum_neg_distrib] at q
  change (∑ t, f t) = 0
  linear_combination q / 2

theorem pinch_product (x y : I → ℂ) : Separable (pinch (product x y)) := by
  let n := Fintype.card (Signs I)
  have pos : 0 < n := Fintype.card_pos
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  let w (_t : Signs I) : ℝ := (n : ℝ)⁻¹
  have h := mixture (fun t => wave t x) (fun t => wave t y) w (fun _ => by unfold w; positivity)
  have g : pinch (product x y) =
      ∑ t : Signs I, w t • product (wave t x) (wave t y) := by
    ext u v : 1
    rw [Matrix.sum_apply]
    simp only [smul_apply,Complex.real_smul,w,Complex.ofReal_inv,apply_wave,← mul_sum]
    by_cases b : v=u ∨ v=u.swap
    · have a (t : Signs I) : factor t (u.1,v.1) (v.2,u.2) = 1 :=
        retained t _ _ ((character u v).mpr b)
      simp [pinch,b,a,← show n = Fintype.card (Signs I) from rfl]
      field_simp
    simp [pinch,b,vanish u v b]
  rw [g]
  exact h

end ClockFlow.Flux.Record
