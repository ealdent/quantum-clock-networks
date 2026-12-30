import ModularTime.BudgetGraph

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [InnerProductSpace ℂ H] in
theorem dense_value {S : Set H} {p : H → Prop}
    (d : Dense S) (c : IsClosed {x | p x}) (h : ∀ x ∈ S, p x) (x : H) : p x :=
  closure_minimal (show S ⊆ {x | p x} from h) c (d x)

theorem budget_extend [CompleteSpace H] (g f : H) {c : ℝ} (p : 0 ≤ c)
    (S : Set (H × H)) (m : ∀ x ∈ S, ∀ y ∈ S, account g f c x y)
    (d : Dense ((Submodule.span ℂ (Prod.fst '' S)):Set H))
    (r : ∀ x ∈ S, ⟪g,x.2⟫_ℂ = 0) :
    ∃ T : H →L[ℂ] H, (∀ x ∈ S, T x.1 = x.2) ∧ (∀ x : H, ⟪g,T x⟫_ℂ = 0) ∧
      ∀ x : H, ‖T x‖^2+‖⟪g,x⟫_ℂ‖^2+c*‖⟪f,x⟫_ℂ‖^2 = ‖x‖^2 := by
  let V := Submodule.span ℂ S
  have v : Dense (Prod.fst '' (V:Set (H × H))) := by
    change Dense ((V.map (LinearMap.fst ℂ H H)):Set H)
    rw [show V = Submodule.span ℂ S from rfl, Submodule.map_span]
    exact d
  have h (x : H × H) (a : x ∈ V) : ‖x.2‖ ≤ ‖x.1‖ := by
    have w := read_account (on_span m a a)
    nlinarith [norm_nonneg x.1, sq_nonneg ‖⟪g,x.1⟫_ℂ‖,mul_nonneg p (sq_nonneg ‖⟪f,x.1⟫_ℂ‖)]
  obtain ⟨T,e⟩ := build V h v
  refine ⟨T,fun x a => e _ (Submodule.subset_span a),?_,?_⟩
  · apply dense_value v (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨x,a,rfl⟩
    rw [e _ a]
    change x ∈ Submodule.span ℂ S at a
    induction a using Submodule.span_induction with
    | mem x t => exact r x t
    | zero => simp
    | add x y _ _ i j => simp [inner_add_right,i,j]
    | smul c x _ i => simp [inner_smul_right,i]
  apply dense_value v (isClosed_eq (by fun_prop) (by fun_prop))
  rintro _ ⟨x,a,rfl⟩
  rw [e _ a]
  exact read_account (on_span m a a)

end ModularTime.Comparison.Noise
end
