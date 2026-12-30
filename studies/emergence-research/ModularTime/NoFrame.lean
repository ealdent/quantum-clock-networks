import ModularTime.NoPath

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def V (u : ι → H) (s : Finset ι) := Submodule.span ℂ (u '' (s : Set ι))

instance finiteV (u : ι → H) (s : Finset ι) : FiniteDimensional ℂ (V u s) :=
  Module.Finite.span_of_finite ℂ (s.finite_toSet.image u)

theorem member (u : ι → H) {s : Finset ι} {i : ι} (h : i ∈ s) :
    u i ∈ V u s := Submodule.subset_span ⟨i,h,rfl⟩

theorem frame {u : ι → H} (h : Unit u) {s : Finset ι} (e : s.Nonempty) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : V u s, ‖x‖ ≤ A * ∑ i ∈ s, ‖⟪u i,(x:H)⟫_ℂ‖ := by
  classical
  letI := FiniteDimensional.proper ℂ (V u s)
  let f := fun x : V u s => ∑ i ∈ s, ‖⟪u i,(x:H)⟫_ℂ‖
  have ne : (Metric.sphere (0:V u s) 1).Nonempty := by
    obtain ⟨i,hi⟩ := e
    refine ⟨⟨u i,member u hi⟩, ?_⟩
    rw [Metric.mem_sphere,dist_zero_right]; exact h i
  obtain ⟨z,hz,le⟩ := (isCompact_sphere (0:V u s) 1).exists_isMinOn ne
    (f := f) (Continuous.continuousOn (by unfold f; fun_prop))
  have pos : 0 < f z := by
    have a : 0 ≤ f z := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    refine a.lt_of_ne ?_
    intro zeroSum
    have b : ∀ i ∈ s, ⟪u i,(z:H)⟫_ℂ = 0 := by
      have r := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ s) => norm_nonneg ⟪u i,(z:H)⟫_ℂ)).mp zeroSum.symm
      exact fun i hi => norm_eq_zero.mp (r i hi)
    have orth : ∀ x : H, x ∈ V u s → ⟪x,(z:H)⟫_ℂ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem a h' => obtain ⟨i,hi,rfl⟩ := h'; exact b i hi
      | zero => exact inner_zero_left _
      | add x y _ _ r t => rw [inner_add_left,r,t,add_zero]
      | smul a x _ r => rw [inner_smul_left,r,mul_zero]
    have t : (z:H) = 0 := inner_self_eq_zero.mp (orth _ z.property)
    have : z = 0 := Subtype.ext t
    simp [this] at hz
  refine ⟨(f z)⁻¹,by positivity,fun x => ?_⟩
  by_cases p : x = 0
  · subst x; simp
  have q := norm_pos_iff.mpr p
  let a : ℂ := ↑‖x‖⁻¹
  have l : ‖a‖ = ‖x‖⁻¹ := by simp [a]
  have v : a • x ∈ Metric.sphere (0:V u s) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,l,inv_mul_cancel₀ q.ne']
  have t : f z ≤ f (a • x) := le v
  have r : f (a • x) = ‖x‖⁻¹ * f x := by
    unfold f
    simp only [Submodule.coe_smul,inner_smul_right,norm_mul,l,Finset.mul_sum]
  rw [r,le_inv_mul_iff₀ q] at t
  rw [le_inv_mul_iff₀ pos,mul_comm]
  exact t

end ModularTime.Depth

