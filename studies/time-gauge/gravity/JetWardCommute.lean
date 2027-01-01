import JetWardCyclic

/-! # Null-preserving normal actions commute on the full cyclic quotient -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ Half
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1180000

variable (u : Interaction) (Λ : ℝ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Wave →ₗ[ℂ] E)

theorem nested_symmetric (hs : ∀ X, DensityCov.SymmetricOn (cyclic u Λ) J (D X)) :
    NestedSymmetric u Λ J := by
  intro k _ t _ f g
  exact hs (Positivity.axisShift 0 t)
    (nested_mem u Λ _ _ (seed_mem u Λ)) (nested_mem u Λ _ _ (seed_mem u Λ))

theorem normal_descends (hs : ∀ N, DensityCov.SymmetricOn (cyclic u Λ) J (halfH u Λ N)) :
    ∀ N, DensityCov.Descends (cyclic u Λ) J (halfH u Λ N) :=
  fun N => DensityCov.SymmetricOn.descends (hs N) (fun h => normal_mem u Λ N h)

variable (hs : NestedSymmetric u Λ J)
  (hn : ∀ N, DensityCov.Descends (cyclic u Λ) J (halfH u Λ N))

include hs in
theorem two_or_more (x : R) (xs : List R) (z : R) : J (nested u Λ (x::xs) z seed) = 0 := by
  cases xs with
  | nil =>
    rw [nested_cons,nested_nil,br_apply,halfH_seed,halfH_seed,halfH_atom,halfH_atom]
    have e : mult (halfU u Λ x) (atom (halfU u Λ z)) =
        mult (halfU u Λ z) (atom (halfU u Λ x)) := by
      rw [← mult_seed,← mult_seed]
      exact LinearMap.congr_fun (mult_comm _ _) _
    rw [e,sub_self,map_zero]
  | cons y ys => exact nested_null u Λ J hs _ _ (by simp)

include hs hn

/-- Moving one normal through the nested bracket inserts either one
additional commutator or a normal acting on an already null vector. -/
theorem nested_word (x : R) (xs : List R) (z : R) (ys : List R) :
    J (nested u Λ (x::xs) z (word u Λ ys)) = 0 := by
  induction ys generalizing x xs with
  | nil => exact two_or_more u Λ J hs _ _ _
  | cons y ys ih =>
    have e := ih y (x::xs)
    rw [nested_cons,br_apply,map_sub,sub_eq_zero] at e
    rw [word_cons,← e]
    exact hn y (nested_mem u Λ _ _ (word_mem u Λ ys)) (ih x xs)

theorem nested_cyclic {p : Wave} (hp : p ∈ cyclic u Λ) (x : R) (xs : List R) (z : R) :
    J (nested u Λ (x::xs) z p) = 0 := by
  unfold cyclic at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨ys,rfl⟩ := hp
    exact nested_word u Λ J hs hn x xs z ys
  | zero => rw [map_zero,map_zero]
  | add p q _ _ ih ik => rw [map_add,map_add,ih,ik,zero_add]
  | smul r p _ ih => rw [map_smul,map_smul,ih,smul_zero]

theorem cyclic_commute {p : Wave} (hp : p ∈ cyclic u Λ) (N M : R) :
    J (halfH u Λ N (halfH u Λ M p)) = J (halfH u Λ M (halfH u Λ N p)) := by
  have h := nested_cyclic u Λ J hs hn hp N [] M
  rwa [nested_cons,nested_nil,br_apply,map_sub,sub_eq_zero] at h

theorem structure_null {p : Wave} (hp : p ∈ cyclic u Λ) (N M : R) :
    J (structureShift N M p) = 0 := by
  rw [structure_eq u Λ,map_smul,map_sub,cyclic_commute u Λ J hs hn hp,sub_self,smul_zero]

theorem word_perm {xs ys : List R} (e : xs.Perm ys) :
    J (word u Λ xs) = J (word u Λ ys) := by
  induction e with
  | nil => rfl
  | cons f h ih =>
    rw [word_cons,word_cons]
    exact DensityCov.Descends.congr (hn f) (word_mem u Λ _) (word_mem u Λ _) ih
  | swap f g xs =>
    rw [word_cons,word_cons,word_cons,word_cons]
    exact cyclic_commute u Λ J hs hn (word_mem u Λ xs) _ _
  | trans _ _ ih ik => exact ih.trans ik

#print axioms nested_symmetric
#print axioms normal_descends
#print axioms nested_word
#print axioms nested_cyclic
#print axioms cyclic_commute
#print axioms structure_null
#print axioms word_perm
end ADM.Quantum.JetWard
