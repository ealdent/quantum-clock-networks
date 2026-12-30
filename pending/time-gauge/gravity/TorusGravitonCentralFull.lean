import TorusGravitonCentralBase

/-! # From genuine Fock spectator identities to physical support

The compression proof allows full operators that do not preserve charge.
Their compressed matrix coefficients are evaluated only between neutral states.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


open AntiWick (basis basis_left)
open AntiWick.Infinite (embed split_occupation)
open TorusQuantum (Mode Occ)
open Fluct (Rest seat)

abbrev FullOp := Space →L[ℂ] Space

/-- Orthogonal compression through the physical inclusion. -/
def compress (B : FullOp) : End :=
  neutral.subtypeL.adjoint.comp (B.comp neutral.subtypeL)

theorem compress_inner (B : FullOp) (x y : Hilbert) :
    ⟪x,compress B y⟫_ℂ = ⟪x.val,B y.val⟫_ℂ := by
  rw [compress,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- Both signs at each spectator site retain their complete sets of
one-mode matrix units. -/
def Spectators (S : Finset Site) (B : FullOp) : Prop :=
  ∀ i ∉ S, ∀ (d : Bool) (k l : ℕ), Commute B (Fluct.E (.inr (i,d)) k l)

theorem compress_supported {B : FullOp} (hB : Spectators S B) :
    Supported S (compress B) := by
  intro i hi k l
  have he : Commute B (E i k l) :=
    (hB i hi true k l).mul_right (hB i hi false k l)
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left,restricted_adjoint,compress_inner,
    compress_inner,restricted_apply,restricted_apply,← E_adjoint,
    ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply,he.eq]

theorem supported_of_restriction {B : FullOp} (hB : Spectators S B)
    (ha : ∀ x : Hilbert, (A x).val = B x.val) : Supported S A := by
  have he : A = compress B := by
    refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
    rw [compress_inner,← ha]
    rfl
  exact he.symm ▸ compress_supported hB

/-- A tensor product with the identity on every mode outside S, expressed
directly in the full Fock occupation basis. -/
def Tensor (S : Finset Site) (B : FullOp) : Prop :=
  ∃ F : Occ S → Occ S → ℂ, ∀ (μ ν : Occ S) (a b : AllOcc),
    (∀ j, embed S j ∉ a) → (∀ j, embed S j ∉ b) →
    ⟪basis AllMode (μ.map (embed S) + a),B (basis AllMode (ν.map (embed S) + b))⟫_ℂ =
      if a = b then F μ ν else 0

private theorem off_embed (hi : i ∉ S) (d : Bool) (j : Mode S) :
    embed S j ≠ .inr (i,d) := by
  rcases j with j|⟨j,b⟩
  · simp
  · intro he
    have h : j.val = i := congrArg Prod.fst (Sum.inr.inj he)
    exact hi (h ▸ j.property)

private theorem tensor_slot {B : FullOp} (hB : Tensor S B) {p : AllMode}
    (hp : ∀ j, embed S j ≠ p) (n m : ℕ) (r s : Rest p) :
    ⟪basis AllMode (seat p n r),B (basis AllMode (seat p m s))⟫_ℂ =
      if n = m then ⟪basis AllMode r.val,B (basis AllMode s.val)⟫_ℂ else 0 := by
  obtain ⟨F,hF⟩ := hB
  obtain ⟨μ,a,ha,hμ⟩ := split_occupation (embed S) r.val
  obtain ⟨ν,b,hb,hν⟩ := split_occupation (embed S) s.val
  have hpa : p ∉ a := fun h => r.property (ha ▸ Multiset.mem_add.mpr (Or.inr h))
  have hpb : p ∉ b := fun h => s.property (hb ▸ Multiset.mem_add.mpr (Or.inr h))
  have hseat (k : ℕ) (u : AllOcc) (hu : ∀ j, embed S j ∉ u) :
      ∀ j, embed S j ∉ Multiset.replicate k p + u := by
    intro j
    rw [Multiset.mem_add,Multiset.mem_replicate]
    exact not_or.mpr ⟨fun h => hp j h.2,hu j⟩
  have he : Multiset.replicate n p + a = Multiset.replicate m p + b ↔ n = m ∧ a = b := by
    simpa only [seat,Subtype.mk.injEq] using
      Fluct.seat_eq p n m ⟨a,hpa⟩ ⟨b,hpb⟩
  rw [seat,seat,← ha,← hb,add_left_comm (Multiset.replicate n p),
    add_left_comm (Multiset.replicate m p),hF μ ν _ _ (hseat n _ hμ) (hseat m _ hν),
    hF μ ν a b hμ hν]
  split
  · next h => rw [if_pos (he.mp h).1,if_pos (he.mp h).2]
  next h =>
    by_cases e : n = m
    · rw [if_pos e,if_neg (fun he' => h (he.mpr ⟨e,he'⟩))]
    rw [if_neg e]

theorem Tensor.spectators {B : FullOp} (hB : Tensor S B) : Spectators S B := by
  intro i hi d n m
  let p : AllMode := .inr (i,d)
  have hh := tensor_slot hB (off_embed hi d)
  apply Fluct.on_seats p
  intro k s
  apply lp.ext
  funext μ
  obtain ⟨l,r,rfl⟩ := Fluct.seats_cover p μ
  rw [← basis_left,← basis_left,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left (Fluct.E p n m),Fluct.E_adjoint,
    Fluct.E_basis,Fluct.E_basis]
  by_cases hk : k = m
  · subst k
    by_cases hl : l = n
    · subst l
      rw [if_pos rfl,if_pos rfl,hh,hh,if_pos rfl,if_pos rfl]
    rw [if_pos rfl,if_neg hl,hh,if_neg hl,inner_zero_left]
  by_cases hl : l = n
  · subst l
    rw [if_neg hk,if_pos rfl,map_zero,inner_zero_right,hh,if_neg (Ne.symm hk)]
  rw [if_neg hk,if_neg hl,map_zero,inner_zero_right,inner_zero_left]

theorem Tensor.supported {B : FullOp} (hB : Tensor S B) : Supported S (compress B) :=
  compress_supported hB.spectators

open AntiWick.Infinite (cylinderOp cylinder cylinder_measurable cylinder_bound operator)

/-- All bounded measurable real cylindrical symbols with the exact
translation symmetry of the physical anti-Wick construction. -/
theorem supported_cylinder (f : (Mode S → ℂ) → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (hi : ∀ j : I, AntiWick.Invariant (TorusQuantum.component j) f) :
    Supported S (cylinderOp f hf hC hi) := by
  let B := operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hC)
  have ht : Tensor S B := by
    refine ⟨fun μ ν => ⟪basis (Mode S) μ, AntiWick.operator f hf hC (basis (Mode S) ν)⟫_ℂ,
      fun μ ν a b ha hb => ?_⟩
    exact AntiWick.Infinite.operator_tensor (embed S) f hf hC μ ν a b ha hb
  exact supported_of_restriction ht.spectators (fun _ => rfl)

#print axioms compress_supported
#print axioms Tensor.supported
#print axioms supported_cylinder

end ADM.Quantum.Osgood.Pair.Central
