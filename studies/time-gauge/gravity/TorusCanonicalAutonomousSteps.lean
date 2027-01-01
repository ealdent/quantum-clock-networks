import TorusCanonicalAutonomousRank
/-! # Progress locality of the control constraint -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {L : ι → ℕ} {G : Book A →L[ℂ] Book A}

open scoped Classical

theorem neighbors_symm {m n : ℕ} (h : neighbor m n) : neighbor n m := by
  rcases h with h|h|h
  · exact .inl h.symm
  · exact .inr (.inr h)
  exact .inr (.inl h)

theorem adjacent_constraint [Fintype κ] (m : Program A κ)
    (h : ∀ e, neighbor (L (m.link e).src) (L (m.link e).dst)) :
    Serial L (constraint m) := by
  intro x i hx
  let z : Book A := WithLp.toLp 2 (fun j => if j = i then (constraint m x) j else 0)
  have hz (j : ι) (hj : j ≠ i) : z j = 0 := if_neg hj
  have H : ⟪z,constraint m x⟫_ℂ = 0 := by
    rw [constraint,ContinuousLinearMap.sum_apply,inner_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    by_cases hs : (m.link e).src = i
    · have hh := h e
      rw [hs] at hh
      rw [Link.error_at _ x,hx _ hh,hx (m.link e).src (.inl (congrArg L hs.symm)),map_zero,sub_zero,inner_zero_right]
    by_cases hd : (m.link e).dst = i
    · have hh := neighbors_symm (h e)
      rw [hd] at hh
      rw [Link.error_at _ x,hx _ hh,hx (m.link e).dst (.inl (congrArg L hd.symm)),map_zero,sub_zero,inner_zero_right]
    rw [Link.error_at _ z,hz _ hd,hz _ hs,map_zero,sub_zero,inner_zero_left]
  rw [PiLp.inner_apply,Finset.sum_eq_single i] at H
  · have h₀ : z i = (constraint m x) i := if_pos rfl
    rw [h₀] at H
    exact inner_self_eq_zero.mp H
  · exact fun j _ hj => by rw [hz _ hj,inner_zero_left]
  simp

omit [Fintype ι] in
theorem cube_serial {m : Program A κ} {idx : ℕ → ι} (h : Route m idx) (d : ℕ) :
    Serial (fun S => S.card) (constraint (cube h d)) :=
  adjacent_constraint _ fun e => .inr (.inr (card_inc e.1 e.2))

#print axioms neighbors_symm
#print axioms adjacent_constraint
#print axioms cube_serial

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
