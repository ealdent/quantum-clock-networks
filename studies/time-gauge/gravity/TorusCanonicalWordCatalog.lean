import TorusCanonicalWordGrowingEpoch
/-! # A finite set of rational tables suffices for an entire Fourier box -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


private theorem pair_close (z : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ∃ p : ℚ × ℚ, ‖Complex.mk (p.1:ℝ) (p.2:ℝ) - z‖ ≤ δ := by
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (by linarith : z.re - δ/2 < z.re + δ/2)
  obtain ⟨y,hy,hy'⟩ := exists_rat_btwn (by linarith : z.im - δ/2 < z.im + δ/2)
  refine ⟨(x,y),(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  change |(x:ℝ) - z.re| + |(y:ℝ) - z.im| ≤ δ
  exact (add_le_add (abs_le.mpr (by constructor <;> linarith : -(δ/2) ≤ (x:ℝ) - z.re ∧
    (x:ℝ)-z.re ≤ δ/2)) (abs_le.mpr (by constructor <;> linarith :
      -(δ/2) ≤ (y:ℝ)-z.im ∧ (y:ℝ)-z.im ≤ δ/2))).trans_eq (add_halves _)

/-- This finite list concerns the rational tables only. Real pulse strengths
    and the interferometer phase are additional controls. -/
def Catalog (P : Apparatus ρ w D) (h : ℝ) (n m : ℕ) (F : Finset (Rationals P h)) : Prop :=
  ∀ q : Source, InBox m q → ∃ A ∈ F, ∀ k,
    ‖values P h A k - load P h q k‖ ≤ precision P h n

theorem catalog_exists (P : Apparatus ρ w D) (hh : 0 < h) (n m : ℕ) :
    ∃ F : Finset (Rationals P h), Catalog P h n m F := by
  classical
  let g := fun z : Box m => (fun k => array z k.val : Table P h)
  have hc : Continuous g := continuous_pi fun k =>
    continuous_subtype_val.comp (continuous_apply k.val)
  have hp := half_pos (precision_pos P h n hh)
  obtain ⟨J,_,hJ,hj⟩ := (isCompact_range hc).finite_cover_balls hp
  choose A hA using fun (f : Table P h) k => pair_close (f k) hp
  refine ⟨hJ.toFinset.image A,?_⟩
  rintro q ⟨z,hz⟩
  obtain ⟨f,hf,hd⟩ := mem_iUnion₂.mp (hj (mem_range_self z))
  refine ⟨A f,Finset.mem_image_of_mem A (hJ.mem_toFinset.mpr hf),?_⟩
  intro k
  have hk := (_root_.Metric.mem_ball.mp hd).le
  rw [dist_comm,dist_eq_norm] at hk
  have hdiff := (norm_le_pi_norm (f - g z) k).trans hk
  have hval : g z k = load P h q k := congrFun hz k.val
  rw [← hval]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f k) _).trans
    ((add_le_add (hA f k) hdiff).trans_eq (add_halves _))

theorem Catalog.both {F : Finset (Rationals P h)} (hf : Catalog P h n m F)
    {b₁ b₂ : Trial} (h₁ : Fits m 1 m b₁) (h₂ : Fits m 1 m b₂)
    (hs : b₁.standard = b₂.standard) :
    ∃ W : Built P h n b₁, ∃ Z : Built P h n b₂, W.B = Z.B ∧
      W.A ∈ F ∧ Z.A ∈ F ∧ W.B ∈ F := by
  obtain ⟨A,ha,hA⟩ := hf b₁.detector (h₁.1 true)
  obtain ⟨B,hb,hB⟩ := hf b₁.standard (h₁.1 false)
  obtain ⟨C,hc,hC⟩ := hf b₂.detector (h₂.1 true)
  let W : Built P h n b₁ := ⟨A,B,hA,hB⟩
  have hB' := hB
  rw [hs] at hB'
  let Z : Built P h n b₂ := ⟨C,B,hC,hB'⟩
  exact ⟨W,Z,rfl,ha,hc,hb⟩

#print axioms catalog_exists
#print axioms Catalog.both

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
