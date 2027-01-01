import SliceSymbol

/-! # The order-one change from local corrections to lapse operators -/
noncomputable section
namespace ADM.Slice.Coupling
open Module Symbol
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000

section Algebra
variable {D : Type*} [AddCommGroup D] [Module ℂ D]
private theorem jac (K L P : End ℂ D) :
    br (br K L) P = br (br K P) L + br K (br L P) := by
  simp only [br,sub_mul,mul_sub,mul_assoc]
  abel

private theorem br_sub (K L P : End ℂ D) :
    br (K-L) P = br K P - br L P := by
  simp only [br,sub_mul,mul_sub]
  abel

private theorem br_right_add (K L P : End ℂ D) :
    br K (L+P) = br K L + br K P := by
  simp only [br,add_mul,mul_add]
  abel

/-- The leading changes use only the unperturbed symbols and the
values of the multipliers. No time or embedding derivative of a
correction is taken. -/
theorem expansion {A B P : End ℂ D} (K L : End ℂ D)
    (ha : br A P = 0) (hb : br B P = 0) :
    br (br (K+A) (L+B) - br K L) P = br (br K P) B + br A (br L P) := by
  rw [br_sub,jac (K+A) (L+B) P,jac K L P,br_add K A P,br_add L B P,ha,hb,
    add_zero,add_zero,br_right_add _ L B,br_add K A (br L P)]
  abel
end Algebra

variable {Ω E : Type*} [AddCommGroup E] [Module ℂ E]
    {D : Submodule ℂ (Ω → E)} {p : Ω → ℂ} {hp : Stable D p}
    {K L A B : End ℂ D} {k l a b : Ω → End ℂ E}

/-- Exact formula before imposing closure on either commutator. -/
theorem mixed_symbol (hK : Leibniz K hp k) (hL : Leibniz L hp l)
    (ha : Acts A a) (hb : Acts B b) :
    Acts (br (br (K+A) (L+B) - br K L) (mult hp))
      (fun o => br (k o) (b o) + br (a o) (l o)) := by
  rw [expansion K L (ha.commutes hp) (hb.commutes hp)]
  intro o w
  rw [LinearMap.add_apply,map_add,LinearMap.add_apply]
  rw [br_apply,br_apply A,map_sub,map_sub,hK.acts,hb,hb,hK.acts,ha,hL.acts,hL.acts,ha]
  rfl

/-- Only the value of the scalar-coordinate test at the chosen point
is needed. In particular a zero-order discrepancy of the RHS is harmless. -/
theorem mixed_at (hK : Leibniz K hp k) (hL : Leibniz L hp l)
    (ha : Acts A a) (hb : Acts B b) (o : Ω)
    (hs : Function.Surjective (evaluation D o))
    (he : ∀ w, evaluation D o (br (br (K+A) (L+B) - br K L) (mult hp) w) = 0) :
    br (k o) (b o) + br (a o) (l o) = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := hs v
  exact (mixed_symbol hK hL ha hb o w).symm.trans (he w)

theorem mixed (hK : Leibniz K hp k) (hL : Leibniz L hp l)
    (ha : Acts A a) (hb : Acts B b)
    (he : br (br (K+A) (L+B) - br K L) (mult hp) = 0)
    (o : Ω) (hs : Function.Surjective (evaluation D o)) :
    br (k o) (b o) + br (a o) (l o) = 0 :=
  mixed_at hK hL ha hb o hs (by simp only [he,LinearMap.zero_apply,map_zero,implies_true])

theorem mixed_iff (hK : Leibniz K hp k) (hL : Leibniz L hp l)
    (ha : Acts A a) (hb : Acts B b)
    (hs : ∀ o, Function.Surjective (evaluation D o)) :
    br (br (K+A) (L+B) - br K L) (mult hp) = 0 ↔
      ∀ o, br (k o) (b o) + br (a o) (l o) = 0 := by
  refine ⟨fun he o => mixed hK hL ha hb he o (hs o),fun he => ?_⟩
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext o
  change evaluation D o (br (br (K+A) (L+B) - br K L) (mult hp) w) = 0
  exact (mixed_symbol hK hL ha hb o w).trans (DFunLike.congr_fun (he o) (evaluation D o w))

/-- With a centered multiplier, just one tested section per vector. -/
theorem mixed_test (hK : Leibniz K hp k) (hL : Leibniz L hp l)
    (ha : Acts A a) (hb : Acts B b) {o : Ω}
    (hz : Centered (evaluation D o) (mult hp))
    (hc : ∀ v : E, (fun _ : Ω => v) ∈ D)
    (ht : ∀ v, (br (K+A) (L+B) (mult hp ⟨_,hc v⟩)).val o =
                 (br K L (mult hp ⟨_,hc v⟩)).val o) :
    br (k o) (b o) + br (a o) (l o) = 0 := by
  apply LinearMap.ext
  intro v
  have h := mixed_symbol hK hL ha hb o ⟨_,hc v⟩
  rw [br_apply,map_sub,hz,sub_zero,LinearMap.sub_apply,map_sub] at h
  exact h.symm.trans (sub_eq_zero.mpr (ht v))

#print axioms expansion
#print axioms mixed_symbol
#print axioms mixed_at
#print axioms mixed_iff
#print axioms mixed_test
end ADM.Slice.Coupling
