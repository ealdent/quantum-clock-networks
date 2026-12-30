import ModularTime.UnitSection

/-! Uniform separation near each nonconstant phase, and a quadratic
lower bound on distance to the model span near the constant phase. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}

theorem transverse (c : cuts B F T) (e : sharp F T i) (o : J) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ torus J, z o = line F T i o →
      ‖z-line F T i‖ ≤ C*(‖B z‖+‖z-line F T i‖^2) := by
  let y := line F T i
  let g := fun v => ‖B v‖+‖normal y v‖
  have a : Continuous g := by unfold g normal;fun_prop
  have h (v) (t : ℝ) (u : 0 < t) : g (t • v) = t^1*g v := by
    simp only [g,B.map_smul_of_tower,normal_scale,norm_smul,Real.norm_eq_abs,
      abs_of_pos u,pow_one,mul_add]
  have p (v) (f : v o = 0) (n : g v = 0) : v = 0 := by
    unfold g at n
    obtain ⟨x,w⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp n
    exact tangent_zero c e (norm_eq_zero.mp x) f (norm_eq_zero.mp w)
  obtain ⟨C,u,l⟩ := homogeneous o 1 (by decide) g a (by intro v;unfold g;positivity) h p
  refine ⟨C,u,fun z m k => ?_⟩
  have d := l (z-y) (sub_eq_zero.mpr k)
  simp only [g,y,map_sub,c.on_line,sub_zero,pow_one] at d
  exact d.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (quadratic (fun _ => radius _ _ _ _) m)) u.le)

theorem shape (c : cuts B F T) (n : Squares.noSquares (hull F T)) (o : J) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : J → ℂ, v o = 0 →
      ‖v‖^2 ≤ C*(‖v‖*(‖B v‖+‖normal (fun _ => 1) v‖)+‖B (squares v)‖) := by
  let g := fun v => ‖v‖*(‖B v‖+‖normal (fun _ => 1) v‖)+‖B (squares v)‖
  have a : Continuous g := by unfold g normal squares;fun_prop
  refine homogeneous o 2 (by decide) g a (by intro v;unfold g;positivity) ?_ ?_
  · intro v t u
    simp only [g,B.map_smul_of_tower,normal_scale,square_scale,norm_smul,Real.norm_eq_abs,
      abs_of_pos u,abs_of_nonneg (sq_nonneg t)]
    ring
  intro v f z
  by_contra l
  have w := norm_pos_iff.mpr l
  unfold g at z
  obtain ⟨j,k⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (norm_nonneg _)).mp z
  obtain ⟨x,y⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp
    ((mul_eq_zero.mp j).resolve_left w.ne')
  exact l (zero_only c n (norm_eq_zero.mp x) f (norm_eq_zero.mp y) (norm_eq_zero.mp k))

end
end ModularTime.Traces
