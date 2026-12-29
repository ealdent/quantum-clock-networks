import GowdyProductSlot

/-! # Lifting a one-site Schur theorem to the incomplete tensor product

The tests at a site can be restricted to any family with scalar bounded
commutant. In particular one may use the position and momentum Weyl
operators, without requiring covariance for every unitary as an input. -/
noncomputable section
namespace ADM.Gowdy.Product
open scoped InnerProductSpace
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 190000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def ScalarCommutant (W : ℝ → ℝ → Op H) : Prop :=
  ∀ A : H →L[ℂ] H, (∀ q p f, A (W q p f) = W q p (A f)) → ∃ c : ℂ, ∀ f, A f = c • f

theorem site_schur (h : Vacuum H) (i : ℕ) (W : ℝ → ℝ → Op H) (hs : ScalarCommutant W)
    (A : Op (Space h)) (hc : ∀ q p x, A (site h i (W q p) x) = site h i (W q p) (A x))
    (V : Op H) (x : Space h) : A (site h i V x) = site h i V (A x) := by
  let B := A.toLinearIsometry.toContinuousLinearMap
  have he : (site h i V).trans A = A.trans (site h i V) := by
    apply ket_ext
    intro g
    refine ext_ket fun f => ?_
    obtain ⟨c,hc'⟩ := hs (block f g i B)
      (fun q p => block_commutes f g i B (W q p) (hc q p))
    have hm (u v : H) :
        ⟪slot f i u,B (site h i V (slot g i v))⟫_ℂ =
        ⟪slot f i u,site h i V (B (slot g i v))⟫_ℂ := by
      obtain ⟨y,rfl⟩ := V.surjective u
      rw [← site_slot,LinearIsometryEquiv.inner_map_map,site_slot,site_slot,← inner_block,
        ← inner_block,hc',hc',inner_smul_right,inner_smul_right,V.inner_map_map]
    simpa only [slot_self] using hm (f.val i) (g.val i)
  exact DFunLike.congr_fun he x

theorem of_weyl (h : Vacuum H) (U : ℕ → Op H) (R : Op (Space h)) (W : ℝ → ℝ → Op H)
    (hs : ScalarCommutant W)
    (hw : ∀ i q p, ∃ V : Op H, (∀ f, U i (W q p f) = V (U i f)) ∧
      ∀ x, R (site h i (W q p) x) = site h i V (R x)) :
    Implements h U R := by
  intro i P Q hp x
  let A := R.trans (site h i (U i)).symm
  have he (D E : Op H) (hd : ∀ f, U i (D f) = E (U i f)) (y : Space h) :
      A (site h i D y) = site h i D (A y) ↔ R (site h i D y) = site h i E (R y) := by
    have ht (z : Space h) : site h i (U i) (site h i D z) = site h i E (site h i (U i) z) :=
      finite_site h (fun _ => U i) i D E hd {i} (by simp) z
    rw [← (site h i (U i)).injective.eq_iff,ht]
    simp only [A,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  refine (he P Q hp x).mp (site_schur h i W hs A ?_ P x)
  intro q p y
  obtain ⟨V,hv,hr⟩ := hw i q p
  exact (he _ _ hv y).mpr (hr y)

#print axioms site_schur
#print axioms of_weyl
end ADM.Gowdy.Product
