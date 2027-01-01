import GowdyPairLabels

/-! # Time reversal on a paired Schrödinger site

Complex conjugation fixes the real Gaussian reference, preserves real
displacements and reverses both momentum labels. -/

noncomputable section
namespace ADM.Gowdy.ArealReverse
open Weyl UV MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 2400

/-- Reverse both momenta, leaving the two positions fixed. -/
def flip (z : Label) : Label := ⟨z.q,-z.p,z.r,-z.s⟩

/-- The transfer matrix in the reversed momentum convention. -/
def rev (M : Step) : Step := ⟨M.a,-M.b,-M.c,M.d⟩

theorem flip_flip (z : Label) : flip (flip z) = z := by simp [flip]

theorem rev_rev (M : Step) : rev (rev M) = M := by simp [rev]

theorem rev_det (M : Step) : (rev M).det = M.det := by simp [rev,Step.det]

theorem flip_transfer (M : Step) (z : Label) :
    flip (Label.transfer M (flip z)) = Label.transfer (rev M) z := by
  simp only [flip,Label.transfer,rev,Step.top,Step.bot]
  congr 1 <;> ring

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise complex conjugation as a conjugate-linear isometric equivalence. -/
def C : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ where
  toFun x := star x
  invFun x := star x
  map_add' x y := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (x+y),Lp.coeFn_add x y,Lp.coeFn_add (star x) (star y),
      Lp.coeFn_star x,Lp.coeFn_star y] with p h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₃,Pi.star_apply,h₂,Pi.add_apply,Pi.add_apply,h₄,h₅]
    exact star_add _ _
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (c • x),Lp.coeFn_smul c x,
      Lp.coeFn_smul (star c) (star x),Lp.coeFn_star x] with p h₁ h₂ h₃ h₄
    rw [h₁,Pi.star_apply,h₂,Pi.smul_apply,starRingEnd_apply,h₃,Pi.smul_apply,h₄,Pi.star_apply]
    exact star_smul _ _
  norm_map' x := by
    change ‖star x‖ = ‖x‖
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_star x),eLpNorm_star]
  left_inv x := star_star x
  right_inv x := star_star x

theorem C_ae (x : Lp ℂ 2 μ) : ⇑(C x) =ᵐ[μ] fun p => star (x p) := Lp.coeFn_star x

theorem C_C (x : Lp ℂ 2 μ) : C (C x) = x := star_star x

theorem C_vacuum : C vacuum = vacuum := by
  apply Lp.ext
  filter_upwards [C_ae vacuum,vacuum_ae] with p hc hv
  rw [hc,hv,← Complex.ofReal_exp,← Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]

theorem C_W (q p : ℝ) (x : H) : C (W q p x) = W q (-p) (C x) := by
  apply Lp.ext
  filter_upwards [C_ae (W q p x),W_ae q p x,W_ae q (-p) (C x),
    Weyl.shift_ae q (C_ae x)] with t hc h₁ h₂ h₃
  rw [hc,h₁,h₂,action,action,h₃,star_mul',phase_star,neg_mul]

theorem C_ket₂ (x y : H) : C (ket₂ x y) = ket₂ (C x) (C y) := by
  have hx : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, C x z.1 = star (x z.1) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (C_ae x)
  have hy : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, C y z.2 = star (y z.2) :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (C_ae y)
  apply Lp.ext
  filter_upwards [C_ae (ket₂ x y),ket₂_ae x y,ket₂_ae (C x) (C y),hx,hy]
    with z hc h₁ h₂ hx' hy'
  rw [hc,h₁,h₂,hx',hy',star_mul']

theorem C_vacuum₂ : C vacuum₂ = vacuum₂ := by rw [vacuum₂,C_ket₂,C_vacuum]

theorem C_W₂ (z : Label) (x : H₂) : C (W₂ z x) = W₂ (flip z) (C x) := by
  refine ket₂_induction x (P := fun u => C (W₂ z u) = W₂ (flip z) (C u))
    (isClosed_eq (C.continuous.comp (W₂ z).continuous)
      ((W₂ (flip z)).continuous.comp C.continuous)) ?_ (by simp) ?_ ?_
  · intro a b
    simp only [W₂,flip,pair_ket₂,C_ket₂,C_W]
  · intro a b ha hb
    simp only [map_add,ha,hb]
  intro c a ha
  rw [map_smul,map_smulₛₗ,map_smulₛₗ,map_smul,ha]

#print axioms flip
#print axioms rev
#print axioms flip_flip
#print axioms rev_rev
#print axioms rev_det
#print axioms flip_transfer
#print axioms C
#print axioms C_ae
#print axioms C_C
#print axioms C_vacuum
#print axioms C_W
#print axioms C_ket₂
#print axioms C_vacuum₂
#print axioms C_W₂

end ADM.Gowdy.ArealReverse
