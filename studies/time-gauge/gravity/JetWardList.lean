import JetWardNull
import Mathlib.Data.List.FinRange

/-! # Right-nested Lie brackets indexed by an ordinary list of lapses -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ Half
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 215000
set_option maxHeartbeats 1100000

variable (u : Interaction) (Λ : ℝ)

def nested (xs : List R) (z : R) : Module.End ℂ Wave :=
  xs.foldr (fun f P => br (halfH u Λ f) P) (halfH u Λ z)

theorem nested_nil (z : R) : nested u Λ [] z = halfH u Λ z := rfl

theorem nested_cons (x : R) (xs : List R) (z : R) :
    nested u Λ (x::xs) z = br (halfH u Λ x) (nested u Λ xs z) := rfl

theorem indexed_lie {ι : Type} [DecidableEq ι] (o : ι) (is : List ι)
    (hi : is.Nodup) (ho : o ∉ is) :
    LieFamily u Λ (insert o is.toFinset) (fun f => nested u Λ (is.map f) (f o)) := by
  induction is with
  | nil =>
    rw [List.toFinset_nil]
    exact .normal o
  | cons i is ih =>
    obtain ⟨hni,hn⟩ := List.nodup_cons.mp hi
    have he : i ≠ o := fun e => ho (List.mem_cons.mpr (Or.inl e.symm))
    have hd : Disjoint ({i} : Finset ι) (insert o is.toFinset) := by simp [Ne.symm he,hni]
    have e := (LieFamily.normal (u:=u) (Λ:=Λ) i).bracket (ih hn (fun h => ho (List.mem_cons_of_mem i h))) hd
    rw [List.toFinset_cons,Finset.insert_comm]
    rw [Finset.singleton_union] at e
    exact e

def indexed (k : ℕ) : Ops (Fin (k+1)) := fun f =>
  nested u Λ (List.ofFn (fun i : Fin k => f i.succ)) (f 0)

theorem indexed_full (k : ℕ) :
    LieFamily u Λ Finset.univ (indexed u Λ k) := by
  let is := List.ofFn (@Fin.succ k)
  have hn : is.Nodup := List.nodup_ofFn_ofInjective (Fin.succ_injective k)
  have hz : (0 : Fin (k+1)) ∉ is := by
    intro h
    obtain ⟨i,hi⟩ := (List.mem_ofFn' _ _).mp h
    exact Fin.succ_ne_zero i hi
  have he : insert 0 is.toFinset = Finset.univ := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_univ,iff_true,List.mem_toFinset]
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ((List.mem_ofFn' _ _).mpr ⟨i,rfl⟩)
  have e := indexed_lie u Λ 0 is hn hz
  rw [he] at e
  simp only [is,List.map_ofFn] at e
  exact e

def nestState (k : ℕ) := state (indexed u Λ k)

theorem nestState_list (xs : List R) (z : R) :
    nestState u Λ xs.length (Fin.cons z xs.get) = nested u Λ xs z seed := by
  simp only [nestState,state,indexed,Fin.cons_succ,Fin.cons_zero,List.ofFn_get]

theorem nested_bound (k : ℕ) : ∃ n, Bound 0 n (nestState u Λ k) :=
  (indexed_full u Λ k).bound 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def NestedSymmetric (J : Wave →ₗ[ℂ] E) :=
  ∀ k, 2 ≤ k → ∀ t, Trig t → ∀ f g,
    ⟪J (shift t (nestState u Λ k f)),J (nestState u Λ k g)⟫_ℂ =
      ⟪J (nestState u Λ k f),J (shift t (nestState u Λ k g))⟫_ℂ

theorem nested_null (J : Wave →ₗ[ℂ] E) (hs : NestedSymmetric u Λ J)
    (xs : List R) (z : R) (hk : 2 ≤ xs.length) : J (nested u Λ xs z seed) = 0 := by
  rw [← nestState_list]
  exact (indexed_full u Λ xs.length).null (by rw [Fintype.card_fin]; omega) J
    (hs xs.length hk) (Fin.cons z xs.get)

theorem nested_null_on {W : Submodule ℂ Wave}
    (hm : ∀ xs z, nested u Λ xs z seed ∈ W)
    (J : Wave →ₗ[ℂ] E) (hs : ∀ X, DensityCov.SymmetricOn W J (D X))
    (xs : List R) (z : R) (hk : 2 ≤ xs.length) : J (nested u Λ xs z seed) = 0 :=
  nested_null u Λ J (fun _ _ _ _ _ _ => hs _ (hm _ _) (hm _ _)) xs z hk

#print axioms indexed_full
#print axioms nested_bound
#print axioms nested_null
#print axioms nested_null_on
end ADM.Quantum.JetWard
