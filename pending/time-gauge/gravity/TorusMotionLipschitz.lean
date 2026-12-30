import TorusMotionIdentityBase

/-! # Uniform spatial estimates from joint analytic dependence on the atlas -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}

open TorusAtlas.Local (JointAt)
open TorusAtlas.Smooth (fundamental fold_cell)
open TorusLapse (Cap)
abbrev Input := TorusAtlas.State

/-- Spatially uniform in a full neighborhood of the reference geometry.
The input can contain all Fourier modes. -/
def FieldLip (s : ℝ) (F : Input → R) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (center s,center s), ∀ x : Point,
    |eval x (F p.1 - F p.2)| ≤ C * ‖p.1-p.2‖

theorem field_lip {F : Input → R} (h : JointAt (center s) F) : FieldLip s F := by
  let P (S : Set Point) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (center s,center s),
    ∀ x ∈ S, |eval x (F p.1 - F p.2)| ≤ C * ‖p.1-p.2‖
  have h₀ : P ∅ := ⟨1,one_pos,Eventually.of_forall fun _ _ hx => False.elim hx⟩
  have hm : ∀ ⦃S T : Set Point⦄, S ⊆ T → P T → P S := by
    rintro S T hs ⟨C,hC,hT⟩
    exact ⟨C,hC,hT.mono fun _ hp x hx => hp x (hs hx)⟩
  have hu : ∀ ⦃S T : Set Point⦄, P S → P T → P (S ∪ T) := by
    rintro S T ⟨C,hC,hS⟩ ⟨D,hD,hT⟩
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [hS,hT] with p hp hq x hx
    rcases hx with hx|hx
    · exact (hp x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hq x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hn : ∀ x ∈ fundamental, ∃ T ∈ 𝓝[fundamental] x, P T := by
    intro x _
    obtain ⟨C,U,hU,hL⟩ := ((h x).contDiffAt (n:=1)).exists_lipschitzOnWith
    rw [nhds_prod_eq] at hU
    obtain ⟨V,hV,T,hT,hsub⟩ := mem_prod_iff.mp hU
    refine ⟨T,mem_nhdsWithin_of_mem_nhds hT,C+1,by positivity,?_⟩
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hV hV] with p hp y hy
    have h₁ : (p.1,y) ∈ U := hsub ⟨hp.1,hy⟩
    have h₂ : (p.2,y) ∈ U := hsub ⟨hp.2,hy⟩
    have he := hL.dist_le_mul _ h₁ _ h₂
    rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm] at he
    rw [map_sub]
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  obtain ⟨C,hC,hV⟩ := (show IsCompact fundamental from isCompact_Icc).induction_on
    (p:=P) h₀ hm hu hn
  refine ⟨C,hC,?_⟩
  filter_upwards [hV] with p hp x
  obtain ⟨y,hy,he⟩ := fold_cell x
  rw [← he]
  exact hp y hy

#print axioms field_lip

end ADM.Quantum.Motion
