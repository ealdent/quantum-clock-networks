import GowdyPhysicalSchur

/-! # Necessary and sufficient implementation on the paired tower

The hypothesis on a unitary is covariance of both independent Weyl
displacements at each frequency. It need not be a product. The result
concerns the ambient Hilbert space before the residual constraint. -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Weyl Position₂ UV Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 215000

private theorem commutes_site (i : ℕ) (A : Op Sector)
    (hc : ∀ z x, A (Local i z x) = Local i z (A x))
    (P : Op H₂) (x : Sector) : A (site h i P x) = site h i P (A x) := by
  let B := A.toLinearIsometry.toContinuousLinearMap
  have he : (site h i P).trans A = A.trans (site h i P) := by
    apply ket_ext
    intro g
    refine ext_ket fun f => ?_
    have hs := schur_pair (block f g i B)
      (fun z => block_commutes f g i B (W₂ z) (hc z))
    have hm (u v : H₂) :
        ⟪slot f i u,B (site h i P (slot g i v))⟫_ℂ =
        ⟪slot f i u,site h i P (B (slot g i v))⟫_ℂ := by
      obtain ⟨y,rfl⟩ := P.surjective u
      rw [← site_slot,LinearIsometryEquiv.inner_map_map,site_slot,site_slot,← inner_block,
        ← inner_block,hs (P v),hs v,inner_smul_right,inner_smul_right,P.inner_map_map]
    simpa only [slot_self] using hm (f.val i) (g.val i)
  exact DFunLike.congr_fun he x

variable (m : ℕ → Step) (hm : ∀ i, (m i).det = 1)

def plane (i : ℕ) : Op H₂ := Weyl.pair (U _ (hm i)) (U _ (hm i))

theorem plane_covariance (i : ℕ) (z : Label) (x : H₂) :
    plane m hm i (W₂ z x) = W₂ (Label.transfer (m i) z) (plane m hm i x) :=
  pair_covariance _ _ _ (Weyl.covariance _ (hm i)) (Weyl.covariance _ (hm i)) z x

theorem covariant_iff (A : Op Sector) :
    Covariant m A ↔ Product.Implements h (plane m hm) A := by
  refine ⟨fun ha i P Q hp x => ?_,fun ha i z => ha i _ _ (plane_covariance m hm i z)⟩
  let V := plane m hm i
  let B := A.trans (site h i V).symm
  have he (D E : Op H₂) (hd : ∀ f, V (D f) = E (V f)) (y : Sector) :
      B (site h i D y) = site h i D (B y) ↔ A (site h i D y) = site h i E (A y) := by
    have ht (z : Sector) : site h i V (site h i D z) = site h i E (site h i V z) :=
      finite_site h (fun _ => V) i D E hd {i} (by simp) z
    rw [← (site h i V).injective.eq_iff,ht]
    simp only [B,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  refine (he P Q hp x).mp (commutes_site i B ?_ P x)
  exact fun z y => (he _ _ (plane_covariance m hm i z) y).mpr (ha i z y)

private theorem commute_rotations (A : Op Sector) (θ : ℕ → ℝ)
    (ha : ∀ i x, A (site h i (R (θ i)) x) = site h i (R (θ i)) (A x))
    (x : Sector) : rotate θ (A x) = A (rotate θ x) := by
  let T := fun i => R (θ i)
  have hcut (n : ℕ) : cutoff h T n (A x) = A (cutoff h T n x) := by
    induction n with
    | zero =>
      have hz : cutoff h T 0 = LinearIsometryEquiv.refl ℂ Sector := by
        apply ket_ext
        intro f
        rw [cutoff_ket,LinearIsometryEquiv.coe_refl,id_eq]
        exact congrArg ket (Subtype.ext (funext fun i => by simp [change_apply]))
      rw [hz]
      rfl
    | succ n ih =>
      have he : cutoff h T (n+1) = (cutoff h T n).trans (site h n (R (θ n))) := by
        apply ket_ext
        intro f
        rw [cutoff_ket,LinearIsometryEquiv.trans_apply,cutoff_ket,site_ket]
        apply congrArg ket
        apply Subtype.ext
        funext i
        by_cases hi : i = n
        · subst i
          simp [change_apply,T]
        · simp [Finset.range_add_one,change_apply,hi]
      rw [he,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,ih,ha]
  have hlim := A.continuous.continuousAt.tendsto.comp
    (implement_tendsto _ _ (rotation_restricted θ) x)
  exact tendsto_nhds_unique ((implement_tendsto _ _ (rotation_restricted θ) (A x)).congr'
    (Eventually.of_forall hcut)) hlim

include hm in
theorem covariant_rotate (A : Op Sector) (ha : Covariant m A) (θ : ℕ → ℝ) (x : Sector) :
    rotate θ (A x) = A (rotate θ x) := by
  apply commute_rotations A θ _ x
  intro i
  exact (covariant_iff m hm A).mp ha i _ _ (fun y => (R_commute (θ i) _ (hm i) y).symm)

include hm in
theorem covariant_fixed (A : Op Sector) (ha : Covariant m A) (x : Sector) :
    A x ∈ fixed ↔ x ∈ fixed := by
  simp only [mem_fixed,shift,covariant_rotate m hm A ha,A.injective.eq_iff]

include hm in
theorem covariant_descends (A : Op Sector) (ha : Covariant m A) :
    ∃ B : Op fixed, ∀ x : fixed, (B x).val = A x.val := by
  have hinv (x : fixed) : A.symm x.val ∈ fixed := by
    apply (covariant_fixed m hm A ha _).mp
    rw [A.apply_symm_apply]
    exact x.property
  let B : Op fixed := {
    toFun := fun x => ⟨A x.val,(covariant_fixed m hm A ha _).mpr x.property⟩
    invFun := fun x => ⟨A.symm x.val,hinv x⟩
    map_add' := fun x y => Subtype.ext (map_add A x.val y.val)
    map_smul' := fun c x => Subtype.ext (map_smul A c x.val)
    norm_map' := fun x => A.norm_map x.val
    left_inv := fun x => Subtype.ext (A.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (A.apply_symm_apply x.val) }
  exact ⟨B,fun _ => rfl⟩

include hm in
theorem criterion :
    (∃ A : Op Sector, Covariant m A) ↔ Summable (fun i => ‖(m i).beta‖^2) := by
  have he (i : ℕ) : ⟪h.val,plane m hm i h.val⟫_ℂ =
      ((1/‖(m i).alpha‖ : ℝ) : ℂ) := pair_U_overlap _ (hm i)
  exact (exists_congr (covariant_iff m hm)).trans
    ((implementable_iff_real h (plane m hm) _ he
      (fun _ => one_div_nonneg.mpr (norm_nonneg _))).trans (pair_deficit_iff m hm))

theorem comparison {ρ : ℝ} (hρ : 0 < ρ) (s t : Time) :
    (∃ A : Op Sector, Covariant (fun i => scaled (freq i) s t) A) ∧
    ((∃ A : Op Sector, Covariant (fun i => raw ρ (freq i) s t) A) ↔ s = t) := by
  rw [criterion _ (fun i => scaled_det (freq_pos i) s.property t.property),
      criterion _ (fun i => raw_det hρ (freq_pos i) s.property t.property)]
  exact ⟨scaled_square s.property t.property,
    (raw_square_iff hρ s.property t.property).trans Subtype.val_inj⟩

#print axioms covariant_iff
#print axioms covariant_rotate
#print axioms covariant_fixed
#print axioms covariant_descends
#print axioms criterion
#print axioms comparison
end ADM.Gowdy.Physical
