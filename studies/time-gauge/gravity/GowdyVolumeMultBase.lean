import GowdyVolumeUnitary
import Mathlib.Topology.ContinuousMap.Bounded.Star

/-! # Fibrewise operators on admissible two-component volume data

The second component is allowed to take values in a varying closed
subspace. Pointwise multiplication and projection preserve this
condition without assumptions on the rank of the factor. -/
noncomputable section
namespace ADM.Gowdy.VolumeMult
open History MeasureTheory Set Filter VolumeProp VolumeChart VolumeUnitary
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)

section Lift
variable (T : ℝ → Fibre E F →ₗ[ℂ] Fibre E F)
    (hm : ∀ x : Kin (Fibre E F), AEStronglyMeasurable (fun b => T b (x b)) volume)
    {K : ℝ} (hb : ∀ b z, ‖T b z‖ ≤ K*‖z‖)
    (hr : ∀ b z, z.ofLp.2 ∈ closure (Set.range (G.B b)) →
      (T b z).ofLp.2 ∈ closure (Set.range (G.B b)))

omit [CompleteSpace E] [CompleteSpace F] in
include hm hb in
private theorem integrable_pair (x : Kin (Fibre E F)) :
    MemLp (fun b => T b (x b)) 2 volume :=
  (Lp.memLp x).of_le_mul (hm x) (Eventually.of_forall fun b => hb b (x b))

private def mapPair (x : Kin (Fibre E F)) : Kin (Fibre E F) :=
  (integrable_pair T hm hb x).toLp _

omit [CompleteSpace E] [CompleteSpace F] in
private theorem mapPair_ae (x : Kin (Fibre E F)) :
    ⇑(mapPair T hm hb x) =ᵐ[volume] fun b => T b (x b) :=
  (integrable_pair T hm hb x).coeFn_toLp

include hr in
private theorem preserves (x : Data G) : mapPair T hm hb x.val ∈ image G 0 := by
  have hx : Admissible G x.val := (range_iff G 0 _).mp x.property
  apply in_image
  filter_upwards [mapPair_ae T hm hb x.val,hx] with b he hx'
  rw [he]
  exact hr _ _ hx'

include T hm hb hr in
private def operator : Data G →L[ℂ] Data G := by
  let L : Data G →ₗ[ℂ] Data G :=
    { toFun := fun x => ⟨mapPair T hm hb x.val,preserves G T hm hb hr x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change mapPair T hm hb (x.val+y.val) = mapPair T hm hb x.val + mapPair T hm hb y.val
        apply Lp.ext
        filter_upwards [mapPair_ae T hm hb (x.val+y.val),Lp.coeFn_add x.val y.val,
          Lp.coeFn_add (mapPair T hm hb x.val) (mapPair T hm hb y.val),
          mapPair_ae T hm hb x.val,mapPair_ae T hm hb y.val] with b h₁ h₂ h₃ h₄ h₅
        rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,map_add]
      map_smul' := by
        intro c x
        apply Subtype.ext
        change mapPair T hm hb (c • x.val) = c • mapPair T hm hb x.val
        apply Lp.ext
        filter_upwards [mapPair_ae T hm hb (c • x.val),Lp.coeFn_smul c x.val,
          Lp.coeFn_smul c (mapPair T hm hb x.val),mapPair_ae T hm hb x.val]
          with b h₁ h₂ h₃ h₄
        rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,map_smul] }
  refine L.mkContinuous K fun x => ?_
  change ‖mapPair T hm hb x.val‖ ≤ K * ‖x.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mapPair_ae T hm hb x.val] with b he
  rw [he]
  exact hb b _

private theorem operator_ae (x : Data G) :
    ⇑(operator G T hm hb hr x).val =ᵐ[volume] fun b => T b (x.val b) :=
  mapPair_ae T hm hb x.val

end Lift

private theorem range_smul (b : ℝ) (c : ℂ) {y : F} (hy : y ∈ closure (Set.range (G.B b))) :
    c • y ∈ closure (Set.range (G.B b)) := by
  have h : MapsTo (fun z : F => c • z) (Set.range (G.B b)) (Set.range (G.B b)) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨c • u,map_smul _ _ _⟩
  exact h.closure (continuous_const.smul continuous_id) hy

/-- A bounded continuous function of log area on the fixed data space. -/
def weight (f : ℝ →ᵇ ℂ) : Data G →L[ℂ] Data G :=
  operator G (fun b => f b • LinearMap.id)
    (fun x => f.continuous.aestronglyMeasurable.smul (Lp.memLp x).1)
    (K := ‖f‖) (fun b z => by
      change ‖f b • z‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm b) (norm_nonneg _))
    (fun b z hy => by
      change (f b • z).ofLp.2 ∈ _
      rw [WithLp.ofLp_smul]
      exact range_smul G b (f b) (y := z.ofLp.2) hy)

theorem weight_ae (f : ℝ →ᵇ ℂ) (Y : Data G) :
    ⇑(weight G f Y).val =ᵐ[volume] fun b => f b • Y.val b := by
  unfold weight
  exact operator_ae G _ _ _ _ Y

private def first : Fibre E F →ₗ[ℂ] Fibre E F where
  toFun z := WithLp.toLp 2 (z.ofLp.1,0)
  map_add' x y := by
    change WithLp.toLp 2 (x.ofLp.1+y.ofLp.1,(0:F)) =
      WithLp.toLp 2 (x.ofLp.1+y.ofLp.1,(0:F)+0)
    rw [zero_add]
  map_smul' c x := by
    change WithLp.toLp 2 (c • x.ofLp.1,(0:F)) = WithLp.toLp 2 (c • x.ofLp.1,c • (0:F))
    rw [smul_zero]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem first_le (z : Fibre E F) : ‖first z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖z.ofLp.1‖^2 + ‖(0:F)‖^2 ≤ ‖z.ofLp.1‖^2 + ‖z.ofLp.2‖^2
  simp

/-- Orthogonal projection onto the first component. -/
def top : Data G →L[ℂ] Data G :=
  operator G (fun _ => first) (fun x => by
    have h : Continuous (first (E := E) (F := F)) :=
      (WithLp.prod_continuous_toLp 2 E F).comp
        ((WithLp.prod_continuous_ofLp 2 E F).fst.prodMk continuous_const)
    exact h.comp_aestronglyMeasurable (Lp.memLp x).1)
    (K := 1) (fun _ z => (first_le z).trans_eq (one_mul _).symm)
    (fun b _ _ => subset_closure ⟨0,map_zero (G.B b)⟩)

theorem top_ae (Y : Data G) :
    ⇑(top G Y).val =ᵐ[volume] fun b => WithLp.toLp 2 ((Y.val b).ofLp.1,(0:F)) := by
  unfold top
  exact operator_ae G _ _ _ _ Y

#print axioms weight
#print axioms weight_ae
#print axioms top
#print axioms top_ae

end ADM.Gowdy.VolumeMult
