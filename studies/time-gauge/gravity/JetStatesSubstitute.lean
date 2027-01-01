import JetStatesTaylor

/-! # Substitution into actual smooth cylinder polynomials -/
noncomputable section
namespace ADM.Quantum.JetStates.Model
open TorusSpace hiding field
open HalfFock
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 950000

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (M : Model V)

def Represents (p : P) (x : V) : Prop :=
  ∃ (fs : List R) (n : ℕ), ∀ es, Covers es fs → ∀ m, n ≤ m → M.taylor es m p = x

theorem represents_lit (z : ℂ) : M.Represents (lit z) (z • M.unit) :=
  ⟨[],0,fun es _ m _ => M.taylor_lit es m z⟩

namespace Represents
variable {M} {p q : P} {x y : V}

theorem add (h : M.Represents p x) (k : M.Represents q y) :
    M.Represents (p+q) (x+y) := by
  obtain ⟨fs,n,h⟩ := h
  obtain ⟨gs,l,k⟩ := k
  refine ⟨fs++gs,max n l,?_⟩
  intro es he m hm
  rw [map_add,h es he.split.1 m (le_of_max_le_left hm),k es he.split.2 m (le_of_max_le_right hm)]

theorem smul (h : M.Represents p x) (c : ℂ) : M.Represents (c • p) (c • x) := by
  obtain ⟨fs,n,h⟩ := h
  exact ⟨fs,n,fun es he m hm => by rw [map_smul,h es he m hm]⟩

theorem field_mul (h : M.Represents p x) (f : R) : M.Represents (field f * p) (M.A f x) := by
  obtain ⟨fs,n,h⟩ := h
  refine ⟨f::fs,n+1,?_⟩
  intro es he m hm
  cases m with
  | zero => omega
  | succ m =>
    rw [M.taylor_field (he f (List.mem_cons_self ..)),h es
      (fun g hg => he g (List.mem_cons_of_mem f hg)) m (by omega)]

theorem unique (h : M.Represents p x) (k : M.Represents p y) : x = y := by
  obtain ⟨fs,n,h⟩ := h
  obtain ⟨gs,l,k⟩ := k
  obtain ⟨es,he⟩ := covers (fs++gs)
  exact (h es he.split.1 _ (le_max_left n l)).symm.trans (k es he.split.2 _ (le_max_right n l))

end Represents

theorem total (p : P) : ∃ x, M.Represents p x := by
  induction p using polys_induction with
  | constant z => exact ⟨_,M.represents_lit z⟩
  | add _ _ h k => exact ⟨_,h.choose_spec.add k.choose_spec⟩
  | step f _ h => exact ⟨_,h.choose_spec.field_mul f⟩

def apply : P →ₗ[ℂ] V where
  toFun p := (M.total p).choose
  map_add' p q := (M.total _).choose_spec.unique ((M.total p).choose_spec.add (M.total q).choose_spec)
  map_smul' c p := (M.total _).choose_spec.unique ((M.total p).choose_spec.smul c)

theorem represents_apply (p : P) : M.Represents p (M.apply p) := (M.total p).choose_spec

theorem apply_lit (z : ℂ) : M.apply (lit z) = z • M.unit :=
  (M.represents_apply _).unique (M.represents_lit z)

theorem apply_one : M.apply 1 = M.unit := (M.apply_lit 1).trans (one_smul _ _)

theorem apply_field (f : R) (p : P) : M.apply (field f * p) = M.A f (M.apply p) :=
  (M.represents_apply _).unique ((M.represents_apply p).field_mul f)

theorem apply_unique (F : P →ₗ[ℂ] V) (hs : F 1 = M.unit)
    (h : ∀ f p, F (field f*p) = M.A f (F p)) : F = M.apply := by
  apply LinearMap.ext
  intro p
  induction p using polys_induction with
  | constant z =>
    rw [M.apply_lit,← hs,← map_smul,← lit_mul,mul_one]
  | add p q ih ik => rw [map_add,map_add,ih,ik]
  | step f p ih => rw [h,M.apply_field,ih]

#print axioms Represents.unique
#print axioms apply_one
#print axioms apply_field
#print axioms apply_unique
end ADM.Quantum.JetStates.Model
