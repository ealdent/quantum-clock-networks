import JetWardCommute

/-! # Consequences when the realization is defined only on cyclic vectors -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ Half
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1150000

variable (u : Interaction) (Λ : ℝ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def cyclicWord (xs : List R) : Cyclic u Λ := ⟨_,word_mem u Λ xs⟩

theorem cyclicWord_nil : cyclicWord u Λ [] = cyclicUnit u Λ := rfl
theorem cyclicWord_cons (x : R) (xs : List R) :
    cyclicWord u Λ (x::xs) = Hcyc u Λ x (cyclicWord u Λ xs) := rfl

/-- Sufficient conditions posed on the actual cyclic domain. -/
structure Core (J : Cyclic u Λ →ₗ[ℂ] E) : Prop where
  axial : ∀ t, Trig t → ∀ p q,
    ⟪J (Dcyc u Λ (Positivity.axisShift 0 t) p),J q⟫_ℂ =
      ⟪J p,J (Dcyc u Λ (Positivity.axisShift 0 t) q)⟫_ℂ
  normal : ∀ N p, J p = 0 → J (Hcyc u Λ N p) = 0

theorem core_of_symmetric (J : Cyclic u Λ →ₗ[ℂ] E)
    (hd : ∀ X p q, ⟪J (Dcyc u Λ X p),J q⟫_ℂ = ⟪J p,J (Dcyc u Λ X q)⟫_ℂ)
    (hn : ∀ N p q, ⟪J (Hcyc u Λ N p),J q⟫_ℂ = ⟪J p,J (Hcyc u Λ N q)⟫_ℂ) :
    Core u Λ J := by
  refine ⟨fun _ _ => hd _,?_⟩
  intro N p hp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [hn,hp,inner_zero_left]

namespace Core
variable {u Λ} {J : Cyclic u Λ →ₗ[ℂ] E} (h : Core u Λ J)
include h

theorem extend : ∃ K : Wave →ₗ[ℂ] E, (∀ p : Cyclic u Λ, K p.val = J p) ∧
    NestedSymmetric u Λ K ∧ ∀ N, DensityCov.Descends (cyclic u Λ) K (halfH u Λ N) := by
  obtain ⟨K,hK⟩ := J.exists_extend
  have e (p : Cyclic u Λ) : K p.val = J p := LinearMap.congr_fun hK p
  refine ⟨K,e,?_,?_⟩
  · intro k _ t ht f g
    let v (f : Fin (k+1) → R) : Cyclic u Λ :=
      ⟨nestState u Λ k f,nested_mem u Λ _ _ (seed_mem u Λ)⟩
    have hs := h.axial t ht (v f) (v g)
    simp only [← e] at hs
    exact hs
  · intro N p hp he
    have hn := h.normal N ⟨p,hp⟩ (by rw [← e]; exact he)
    rw [← e] at hn
    exact hn

theorem commute (N M : R) (p : Cyclic u Λ) :
    J (Hcyc u Λ N (Hcyc u Λ M p)) = J (Hcyc u Λ M (Hcyc u Λ N p)) := by
  obtain ⟨K,hK,hs,hn⟩ := h.extend
  rw [← hK,← hK]
  exact cyclic_commute u Λ K hs hn p.property N M

theorem structure_zero (N M : R) (p : Cyclic u Λ) : J (Scyc u Λ N M p) = 0 := by
  obtain ⟨K,hK,hs,hn⟩ := h.extend
  rw [← hK]
  exact structure_null u Λ K hs hn p.property N M

theorem perm {xs ys : List R} (he : xs.Perm ys) :
    J (cyclicWord u Λ xs) = J (cyclicWord u Λ ys) := by
  obtain ⟨K,hK,hs,hn⟩ := h.extend
  rw [← hK,← hK]
  exact word_perm u Λ K hs hn he

#print axioms core_of_symmetric
#print axioms extend
#print axioms commute
#print axioms structure_zero
#print axioms perm
end Core
end ADM.Quantum.JetWard
