import DeSitterPhysicalAction

/-! # Translation-invariant Hilbert space and descent of all covariant unitaries -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

variable (e : Catalog)

def fixed : Submodule ℂ Space where
  carrier := {x | ∀ u : Point, shift e u x = x}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy u := by rw [map_add,hx u,hy u]
  smul_mem' a _ hx u := by rw [map_smul,hx u]

theorem mem_fixed (x : Space) : x ∈ fixed e ↔ ∀ u, shift e u x = x := Iff.rfl

theorem mem_fixed_action (x : Space) : x ∈ fixed e ↔ ∀ a, action e a x = x := by
  constructor
  · intro h a
    obtain ⟨y,rfl⟩ := wrap_surjective a
    rw [action_wrap,h y]
  · intro h u
    rw [← action_wrap,h]

theorem closed : IsClosed (fixed e : Set Space) := by
  change IsClosed {x : Space | ∀ u : Point, shift e u x = x}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun u => isClosed_eq (shift e u).continuous continuous_id

instance complete : CompleteSpace (fixed e) := (closed e).completeSpace_coe

def ground : fixed e := ⟨Physical.vacuumKet,shift_vacuum e⟩

theorem ground_norm : ‖ground e‖ = 1 := Physical.unit

theorem ground_nonzero : ground e ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [ground_norm]; exact one_ne_zero)

theorem proper : fixed e ≠ ⊤ := by
  intro h
  have he : wrap (fun _ => π) = 0 := faithful e _ (fun j =>
    (mem_fixed_action e _).mp (by rw [h]; exact Submodule.mem_top) _)
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (2*π)).mp (congrFun he 0)
  change n • (2*π) = π at hn
  rw [zsmul_eq_mul] at hn
  have hh : (n:ℝ)*2 = 1 := mul_right_cancel₀ pi_ne_zero (by rw [mul_assoc,hn,one_mul])
  have : n * 2 = 1 := by exact_mod_cast hh
  omega

theorem descends (m : ℕ → Step) (hm : ∀ i, (m i).det = 1)
    (A : Op) (ha : Physical.Covariant m A) (x : Space) :
    A x ∈ fixed e ↔ x ∈ fixed e := by
  simp only [mem_fixed,shift,Physical.covariant_rotate m hm A ha,A.injective.eq_iff]

abbrev Unitary := Product.Op (↥(fixed e))

def restrict (A : Op) (h : ∀ x, A x ∈ fixed e ↔ x ∈ fixed e) : Unitary e where
  toFun x := ⟨A x.val,(h _).mpr x.property⟩
  invFun x := ⟨A.symm x.val,(h _).mp (by rw [A.apply_symm_apply]; exact x.property)⟩
  map_add' x y := Subtype.ext (map_add A x.val y.val)
  map_smul' c x := Subtype.ext (map_smul A c x.val)
  norm_map' x := A.norm_map x.val
  left_inv x := Subtype.ext (A.symm_apply_apply x.val)
  right_inv x := Subtype.ext (A.apply_symm_apply x.val)

/-- Exactly the unitaries implementing the local paired Weyl automorphism
on the ambient space. Their restrictions are onto the physical space. -/
theorem criterion (M : ℝ → Step) (h : ∀ a, 0 < a → (M a).det = 1) :
    (∃ A : Op, Physical.Covariant (fun i => M (k e i)) A ∧
      ∃ B : Unitary e, ∀ x, (B x).val = A x.val) ↔ Square M := by
  have hd (i : ℕ) := h _ (k_pos e i)
  rw [square_iff e,← Physical.criterion _ hd]
  constructor
  · rintro ⟨A,ha,_⟩
    exact ⟨A,ha⟩
  · rintro ⟨A,ha⟩
    exact ⟨A,ha,restrict e A (descends e _ hd A ha),fun _ => rfl⟩

theorem implementable_iff {c : ℝ} (hc : c ≠ 0) (d s t : ℝ) :
    (∃ A : Op, Physical.Covariant (fun i => transform d c (k e i) s t) A ∧
      ∃ B : Unitary e, ∀ x, (B x).val = A x.val) ↔ d = 1 ∨ s = t :=
  (criterion e (fun k => transform d c k s t) (fun _ _ => transform_det _ _ _ _ _)).trans
    (transform_square_iff hc d s t)

#print axioms mem_fixed_action
#print axioms closed
#print axioms ground_nonzero
#print axioms proper
#print axioms descends
#print axioms criterion
#print axioms implementable_iff

end ADM.Quantum.HJ.Flow.DeSitter.Torus
