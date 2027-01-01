import TorusQuadraticImplementBase

/-! # From weak ladder relations to genuine tensor factors -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Implement
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
open AntiWick (basis basis_left)
open Fluct (Rest seat E)
variable {i : AllMode} {A : Finset Site} {B : Space →L[ℂ] Space}
  {U V : Space ≃ₗᵢ[ℂ] Space}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

private theorem factor_ne (m : ℕ) : (Real.sqrt ((m:ℝ)+1):ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

/-- The same matrix on the complementary occupations, independently of
the occupation in the fixed slot. All its off-diagonal blocks are zero. -/
theorem Weak.entries (h : Weak B i) (n m : ℕ) (r s : Rest i) :
    ⟪ket (seat i n r),B (ket (seat i m s))⟫_ℂ =
      if n = m then ⟪ket r.val,B (ket s.val)⟫_ℂ else 0 := by
  have hs (p : Rest i) : seat i 0 p = p.val := by simp [seat]
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rw [if_pos rfl,hs,hs]
    | succ m =>
      have he := h.down r.val (seat i m s)
      rw [lower_zero r.property,inner_zero_left,create_ket,map_smul,inner_smul_right,
        Fluct.count_seat] at he
      rw [hs,Fluct.seat_succ,if_neg (Nat.zero_ne_add_one _)]
      exact (mul_eq_zero.mp he.symm).resolve_left (factor_ne m)
  | succ n ih =>
    cases m with
    | zero =>
      have he := h.up (seat i n r) s.val
      rw [create_ket,inner_smul_left,Complex.conj_ofReal,Fluct.count_seat,
        lower_zero s.property,map_zero,inner_zero_right] at he
      rw [Fluct.seat_succ,hs,if_neg (Nat.succ_ne_zero _)]
      exact (mul_eq_zero.mp he).resolve_left (factor_ne n)
    | succ m =>
      have he := h.up (seat i n r) (seat i (m+1) s)
      rw [create_ket,inner_smul_left,Complex.conj_ofReal,Fluct.count_seat,
        Fluct.seat_succ i m,lower_cons,map_smul,inner_smul_right,Fluct.count_seat,ih m] at he
      rw [Fluct.seat_succ,Fluct.seat_succ]
      apply mul_left_cancel₀ (factor_ne n)
      rw [he]
      by_cases hm : n = m
      · subst m; simp
      simp [hm]

theorem Weak.fixes (h : Weak B i) : SlotAlgebra.fixes B i := by
  intro n m
  apply Fluct.on_seats i
  intro k s
  apply lp.ext
  funext μ
  obtain ⟨l,r,rfl⟩ := Fluct.seats_cover i μ
  rw [← basis_left,← basis_left,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left (Fluct.E i n m),Fluct.E_adjoint,
    Fluct.E_basis,Fluct.E_basis]
  have hmat (a b : ℕ) :
      ⟪basis AllMode (seat i a r),B (basis AllMode (seat i b s))⟫_ℂ =
        if a = b then ⟪ket r.val,B (ket s.val)⟫_ℂ else 0 := h.entries a b r s
  by_cases hk : k = m
  · subst k
    by_cases hl : l = n
    · subst l
      rw [if_pos rfl,if_pos rfl,hmat,hmat,if_pos rfl,if_pos rfl]
    rw [if_pos rfl,if_neg hl,hmat,if_neg hl,inner_zero_left]
  by_cases hl : l = n
  · subst l
    rw [if_neg hk,if_pos rfl,map_zero,inner_zero_right,hmat,if_neg (Ne.symm hk)]
  rw [if_neg hk,if_neg hl,map_zero,inner_zero_right,inner_zero_left]

theorem spectators (h : ∀ i ∉ A, ∀ d : Bool, Weak B (.inr (i,d))) :
    Pair.Central.Spectators A B :=
  fun i hi d => (h i hi d).fixes

theorem supported (h : ∀ i ∉ A, ∀ d : Bool, Weak B (.inr (i,d))) :
    Pair.Central.Supported A (Pair.Central.compress B) :=
  Pair.Central.compress_supported (spectators h)

#print axioms Weak.entries
#print axioms Weak.fixes
#print axioms supported
end ADM.Quantum.Osgood.Quadratic.Implement
