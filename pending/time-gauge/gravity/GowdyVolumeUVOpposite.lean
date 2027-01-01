import GowdyVolumeUVOppositeKet

/-! # The common bounded commutant of the two shear groups

Differentiate matrix elements on two moving number kets. This never
requires the tested bounded operator to preserve a generator domain.
The sum of the generators separates the number indices and the original
generator connects every neighboring pair.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
open Product (Op)
open scoped ComplexConjugate

private theorem generator_entry (U : ℝ → Op Oscillator) (D : ℕ → Oscillator)
    (h₀ : ∀ x, U 0 x = x)
    (hd : ∀ j g, HasDerivAt (fun t => U t (ket j)) (U g ((Complex.I/2) • D j)) g)
    (A : Oscillator →L[ℂ] Oscillator) (ha : ∀ g x, A (U g x) = U g (A x)) (i j : ℕ) :
    ⟪ket i,A (D j)⟫_ℂ = ⟪D i,A (ket j)⟫_ℂ := by
  have h (k : ℕ) : HasDerivAt (fun t => U t (ket k)) ((Complex.I/2) • D k) 0 := by
    simpa only [h₀] using hd k 0
  have hA : HasDerivAt (fun t => A (U t (ket j))) (A ((Complex.I/2) • D j)) 0 :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (h j)
  have ht := (h i).inner ℂ hA
  rw [h₀,h₀,map_smul,inner_smul_right,inner_smul_left,map_div₀,
    Complex.conj_I,map_ofNat,neg_div,neg_mul,← sub_eq_add_neg,← mul_sub] at ht
  have he := ht.unique ((hasDerivAt_const (0:ℝ) ⟪ket i,A (ket j)⟫_ℂ).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp only [ha,LinearIsometryEquiv.inner_map_map]))
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (div_ne_zero Complex.I_ne_zero (by norm_num)))

private theorem basis_sum (x : Oscillator) : HasSum (fun j => x j • ket j) x := by
  refine (lp.hasSum_single ENNReal.ofNat_ne_top x).congr_fun ?_
  intro j
  rw [ket,← lp.single_smul,smul_eq_mul,mul_one]

theorem two_shears (A : Oscillator →L[ℂ] Oscillator)
    (hp : ∀ g x, A (push g x) = push g (A x))
    (hm : ∀ g x, A (opp g x) = opp g (A x)) :
    ∃ c : ℂ, ∀ x, A x = c • x := by
  have hP := generator_entry push positionKet push_zero push_ket_deriv A hp
  have hM := generator_entry opp oppKet opp_zero opp_ket_deriv A hm
  have off (i j : ℕ) (hne : i ≠ j) : ⟪ket i,A (ket j)⟫_ℂ = 0 := by
    have he : ⟪ket i,A (positionKet j + oppKet j)⟫_ℂ =
        ⟪positionKet i + oppKet i,A (ket j)⟫_ℂ := by
      rw [map_add,inner_add_right,inner_add_left,hP,hM]
    rw [position_add_opp,position_add_opp,map_smul,inner_smul_right,inner_smul_left,
      map_add,map_mul,map_ofNat,map_ofNat,Complex.conj_natCast] at he
    have hz : ((j:ℂ)-(i:ℂ)) * ⟪ket i,A (ket j)⟫_ℂ = 0 := by
      linear_combination (1/4:ℂ) * he
    exact (mul_eq_zero.mp hz).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hne))
  let c (j : ℕ) := A (ket j) j
  have hk (j : ℕ) : A (ket j) = c j • ket j := by
    ext i
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply]
    split
    · subst i
      rw [mul_one]
    · rename_i hn
      rw [mul_zero,← coordinate_apply]
      exact off i j hn
  have hd (x : Oscillator) (j : ℕ) : ⟪ket j,A x⟫_ℂ = c j * ⟪ket j,x⟫_ℂ := by
    have h₁ := ((basis_sum x).mapL A).mapL (coordinate j)
    have h₂ := ((basis_sum x).mapL (coordinate j)).const_smul (c j)
    refine h₁.unique (h₂.congr_fun ?_)
    intro i
    rw [map_smul A,hk,map_smul,map_smul,map_smul,coordinate_apply,ket_apply]
    split
    · subst i
      exact smul_comm _ _ _
    · simp
  have hc (j : ℕ) : c (j+1) = c j := by
    have he := hP (j+1) j
    have hs : ⟪positionKet (j+1),ket j⟫_ℂ = (j:ℂ)+1 := by
      have h := generator_entry push positionKet push_zero push_ket_deriv
        (ContinuousLinearMap.id ℂ Oscillator) (fun _ _ => rfl) (j+1) j
      exact h.symm.trans (position_next j)
    rw [hd,position_next,hk,inner_smul_right,hs] at he
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j : (j:ℂ)+1 ≠ 0) he
  have hc₀ (j : ℕ) : c j = c 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hc j).trans ih
  refine ⟨c 0,fun x => ?_⟩
  ext j
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← coordinate_apply j (A x),
    ← coordinate_apply j x,← hc₀ j]
  exact hd x j

#print axioms two_shears

end ADM.Gowdy.VolumeUV
