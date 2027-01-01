import GowdyProductSpace

/-! # Extending a kernel-preserving transformation to the completed tensor space -/
noncomputable section
namespace ADM.Gowdy.Product
open UniformSpace Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h : Vacuum H}

theorem ket_ext (U V : Op (Space h)) (he : ∀ f : Word h, U (ket f) = V (ket f)) :
    U = V := by
  apply LinearIsometryEquiv.ext
  intro x
  refine induction (P := fun y => U y = V y) x (isClosed_eq U.continuous V.continuous)
    he (by simp) ?_ ?_
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  · intro c a ha
    rw [map_smul,map_smul,ha]

def Preserves (F : Word h → Word h) : Prop :=
  ∀ f g, kernel (F f) (F g) = kernel f g

theorem Preserves.linear_inner {F : Word h → Word h} (hf : Preserves F) (x y : Formal h) :
    ⟪Finsupp.linearCombination ℂ (ket ∘ F) x,
      Finsupp.linearCombination ℂ (ket ∘ F) y⟫_ℂ = form x y := by
  simp only [Finsupp.linearCombination_apply, Function.comp_apply, Finsupp.sum, form]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left,inner_smul_right,inner_ket_kernel,hf i j,mul_assoc]

def Preserves.raw {F : Word h → Word h} (hf : Preserves F) : Formal h →ₗᵢ[ℂ] Space h where
  toLinearMap := Finsupp.linearCombination ℂ (ket ∘ F)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hf.linear_inner]
    rfl

def Preserves.extend {F : Word h → Word h} (hf : Preserves F) : Space h →L[ℂ] Space h :=
  hf.raw.toContinuousLinearMap.extend (embed h).toContinuousLinearMap (embed_dense h)
    (embed h).isometry.isUniformInducing

theorem Preserves.extend_embed {F : Word h → Word h} (hf : Preserves F) (x : Formal h) :
    hf.extend (embed h x) = hf.raw x := by
  exact ContinuousLinearMap.extend_eq _ (embed h).toContinuousLinearMap
    (embed_dense h) (embed h).isometry.isUniformInducing x

def Preserves.action {F : Word h → Word h} (hf : Preserves F) : Space h →ₗᵢ[ℂ] Space h where
  toLinearMap := hf.extend.toLinearMap
  norm_map' x := by
    change ‖hf.extend x‖ = ‖x‖
    refine (embed_dense h).induction_on x
      (isClosed_eq hf.extend.continuous.norm continuous_norm) fun a => ?_
    rw [hf.extend_embed, hf.raw.norm_map, (embed h).norm_map]

theorem Preserves.action_ket {F : Word h → Word h} (hf : Preserves F) (a : Word h) :
    hf.action (ket a) = ket (F a) := by
  change hf.extend (embed h (Finsupp.single a 1)) = _
  rw [hf.extend_embed]
  change Finsupp.linearCombination ℂ (ket ∘ F) (Finsupp.single a 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

theorem Preserves.compose {F G : Word h → Word h} (hf : Preserves F) (hg : Preserves G)
    (hi : Function.LeftInverse F G) :
    hf.action.toLinearMap.comp hg.action.toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change hf.action (hg.action x) = x
  refine induction (P := fun y => hf.action (hg.action y) = y) x
    (isClosed_eq (hf.action.continuous.comp hg.action.continuous) continuous_id) ?_
    (by simp) ?_ ?_
  · intro f
    rw [hg.action_ket,hf.action_ket,hi]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  · intro c a ha
    rw [map_smul,map_smul,ha]

def realize {F G : Word h → Word h} (hf : Preserves F) (hg : Preserves G)
    (hfg : Function.LeftInverse F G) (hgf : Function.LeftInverse G F) : Op (Space h) :=
  LinearIsometryEquiv.ofLinearIsometry hf.action hg.action.toLinearMap
    (hf.compose hg hfg) (hg.compose hf hgf)

theorem realize_ket {F G : Word h → Word h} (hf : Preserves F) (hg : Preserves G)
    (hfg : Function.LeftInverse F G) (hgf : Function.LeftInverse G F) (f : Word h) :
    realize hf hg hfg hgf (ket f) = ket (F f) := hf.action_ket f

#print axioms ket_ext
#print axioms Preserves.action
#print axioms realize
#print axioms realize_ket
end ADM.Gowdy.Product
