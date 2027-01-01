import TorusFluctODEBase

/-! # One-slot matrix units on the full countable Fock space -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

/-- The occupations of all modes except the distinguished one. -/
abbrev Rest (i : AllMode) := {μ : AllOcc // i ∉ μ}
abbrev RestSpace (i : AllMode) := ↥(ℓ²(Rest i, ℂ))

def restBasis (i : AllMode) : HilbertBasis (Rest i) ℂ (RestSpace i) :=
  ⟨LinearIsometryEquiv.refl ℂ _⟩

def seat (i : AllMode) (n : ℕ) (r : Rest i) : AllOcc :=
  Multiset.replicate n i + r.val

theorem seat_succ (i : AllMode) (n : ℕ) (r : Rest i) :
    seat i (n+1) r = i ::ₘ seat i n r := by
  rw [seat,Multiset.replicate_succ,Multiset.cons_add,seat]

theorem count_seat (i : AllMode) (n : ℕ) (r : Rest i) :
    (seat i n r).count i = n := by
  rw [seat,Multiset.count_add,Multiset.count_replicate_self,
    Multiset.count_eq_zero_of_notMem r.property,add_zero]

theorem seat_eq (i : AllMode) (n m : ℕ) (r s : Rest i) :
    seat i n r = seat i m s ↔ n = m ∧ r = s := by
  constructor
  · intro h
    have he : n = m := by simpa only [count_seat] using congrArg (Multiset.count i) h
    subst m
    exact ⟨rfl,Subtype.ext (add_left_cancel h)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem seats_cover (i : AllMode) (μ : AllOcc) : ∃ n r, μ = seat i n r := by
  induction μ using Multiset.induction_on with
  | empty => exact ⟨0,⟨0,by simp⟩,by simp [seat]⟩
  | cons j μ ih =>
    obtain ⟨n,r,rfl⟩ := ih
    by_cases h : i = j
    · subst j
      exact ⟨n+1,r,(seat_succ i n r).symm⟩
    exact ⟨n,⟨j ::ₘ r.val,by simp [h,r.property]⟩,by simp [seat,Multiset.add_cons]⟩

theorem on_seats {U V : Space →L[ℂ] Space} (i : AllMode)
    (h : ∀ k r, U (basis AllMode (seat i k r)) = V (basis AllMode (seat i k r))) :
    U = V := by
  apply ContinuousLinearMap.ext
  intro x
  have e := (basis AllMode).hasSum_repr x
  refine (U.hasSum e).unique ((V.hasSum e).congr_fun fun μ => ?_)
  obtain ⟨k,r,rfl⟩ := seats_cover i μ
  rw [map_smul,map_smul,h]

theorem seat_orthonormal (i : AllMode) (n : ℕ) :
    Orthonormal ℂ (fun r => basis AllMode (seat i n r)) :=
  (basis AllMode).orthonormal.comp (seat i n) fun r s h => ((seat_eq i n n r s).mp h).2

/-- Insert exactly n particles in the chosen slot, preserving all other occupations. -/
def insertSlot (i : AllMode) (n : ℕ) : RestSpace i →ₗᵢ[ℂ] Space :=
  (seat_orthonormal i n).orthogonalFamily.linearIsometry

theorem insertSlot_basis (i : AllMode) (n : ℕ) (r : Rest i) :
    insertSlot i n (restBasis i r) = basis AllMode (seat i n r) := by
  classical
  have he : restBasis i r = lp.single 2 r (1:ℂ) := (restBasis i).repr_self r
  rw [he,insertSlot,OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply,one_smul]

theorem insertSlot_adjoint_basis (i : AllMode) (n k : ℕ) (r : Rest i) :
    (insertSlot i n).toContinuousLinearMap.adjoint (basis AllMode (seat i k r)) =
      if k = n then restBasis i r else 0 := by
  classical
  apply (restBasis i).repr.injective
  apply lp.ext
  funext s
  rw [HilbertBasis.repr_apply_apply,ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap,insertSlot_basis,
    orthonormal_iff_ite.mp (basis AllMode).orthonormal,
    HilbertBasis.repr_apply_apply]
  simp only [seat_eq]
  by_cases hk : k = n
  · rw [if_pos hk,orthonormal_iff_ite.mp (restBasis i).orthonormal]
    simp [hk]
  · simp [hk,Ne.symm hk]

/-- The tensor product of |n⟩⟨m| on slot i with the identity on the rest. -/
def E (i : AllMode) (n m : ℕ) : Space →L[ℂ] Space :=
  (insertSlot i n).toContinuousLinearMap.comp (insertSlot i m).toContinuousLinearMap.adjoint

theorem E_basis (i : AllMode) (n m k : ℕ) (r : Rest i) :
    E i n m (basis AllMode (seat i k r)) =
      if k = m then basis AllMode (seat i n r) else 0 := by
  rw [E,ContinuousLinearMap.comp_apply,insertSlot_adjoint_basis]
  split
  · exact insertSlot_basis _ _ _
  · exact map_zero _

theorem E_norm (i : AllMode) (n m : ℕ) : ‖E i n m‖ ≤ 1 := by
  have h : ‖(insertSlot i m).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  have ha : ‖(insertSlot i m).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [E,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map]
  exact ContinuousLinearMap.le_of_opNorm_le _ ha x

theorem E_adjoint (i : AllMode) (n m : ℕ) : (E i n m).adjoint = E i m n := by
  rw [E,E,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]

theorem E_coord (i : AllMode) (n m k : ℕ) (r : Rest i) (x : Space) :
    E i n m x (seat i k r) = if k = n then x (seat i m r) else 0 := by
  rw [← basis_left,← ContinuousLinearMap.adjoint_inner_left,E_adjoint,E_basis]
  split
  · exact basis_left _ _
  · exact inner_zero_left _

theorem E_mul (i : AllMode) (n m k l : ℕ) :
    E i n m * E i k l = if m = k then E i n l else 0 := by
  apply on_seats i
  intro j r
  rw [ContinuousLinearMap.mul_apply,E_basis]
  by_cases h : m = k
  · subst k
    by_cases e : j = l <;> simp [e,E_basis]
  by_cases e : j = l <;> simp [e,h,Ne.symm h,E_basis]

theorem E_vacuum (i : AllMode) (n m : ℕ) :
    ⟪vacuum.val, E i n m vacuum.val⟫_ℂ = if n = 0 ∧ m = 0 then 1 else 0 := by
  let r : Rest i := ⟨0,by simp⟩
  have hv : vacuum.val = basis AllMode (seat i 0 r) := by
    simp only [vacuum,AntiWick.Infinite.ket,seat,r,Multiset.replicate_zero,zero_add]
  rw [hv,E_basis]
  by_cases h : 0 = m
  · rw [if_pos h,orthonormal_iff_ite.mp (basis AllMode).orthonormal]
    simp [seat_eq,← h,eq_comm]
  · simp [h,Ne.symm h]

def unitEntry (i : AllMode) (x : Fock AllMode) (n m : ℕ) : ℂ :=
  ⟪x, E i (2*n) (2*m) x⟫_ℂ

theorem unitEntry_bound (i : AllMode) {x : Fock AllMode} (hx : ‖x‖ ≤ 1) (n m : ℕ) :
    ‖unitEntry i x n m‖ ≤ 1 := by
  have he := (E i (2*n) (2*m)).le_of_opNorm_le (E_norm _ _ _) x
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans
    (he.trans (by simpa using hx)))

theorem unitEntry_initial (i : AllMode) (n m : ℕ) :
    unitEntry i vacuum.val n m = if n = 0 ∧ m = 0 then 1 else 0 := by
  simp [unitEntry,E_vacuum]

#print axioms E_basis
#print axioms E_norm
#print axioms E_adjoint
#print axioms E_mul
#print axioms E_vacuum
#print axioms unitEntry_bound
#print axioms unitEntry_initial

end ADM.Quantum.Osgood.Fluct
