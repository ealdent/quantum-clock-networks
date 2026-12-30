import LatticeChartDomain

/-! # Zero extension of finite TT data

Both quadratures of every new site vanish, and the scale is unchanged.
The input box of a larger regulator pulls back to the same box.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open scoped Topology
open LatticeLift
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeCharge (Site idx synth)

variable {S T U : Finset Site}

/-- Zero extension of either the position or the momentum coordinates. -/
def embedCoord (_h : S ⊆ T) : Coord S →L[ℝ] Coord T :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x i b => extend x (idx i.val b)
    map_add' := by
      intro x y
      funext i b
      simp only [extend,Pi.add_apply]
      split <;> simp
    map_smul' := by
      intro r x
      funext i b
      rw [extend_scale]
      rfl }

@[simp] theorem embedCoord_at (h : S ⊆ T) (x : Coord S) (i : ↥S) (b : Fin 2) :
    embedCoord h x ⟨i.val,h i.property⟩ b = x i b :=
  extend_at x i.val i.property b

theorem embedCoord_outside (h : S ⊆ T) (x : Coord S) (i : ↥T) (hi : i.val ∉ S) (b : Fin 2) :
    embedCoord h x i b = 0 := by
  change extend x (idx i.val b) = 0
  simp [extend,idx,hi]

@[simp] theorem extend_embedCoord (h : S ⊆ T) (x : Coord S) :
    extend (embedCoord h x) = extend x := by
  funext i
  by_cases hi : (i.1,i.2.1) ∈ T
  · exact extend_at (embedCoord h x) _ hi _
  · have hs : (i.1,i.2.1) ∉ S := fun e => hi (h e)
    simp [extend,hi,hs]

@[simp] theorem field_embedCoord (h : S ⊆ T) (x : Coord S) :
    field (embedCoord h x) = field x := by
  have e : synth S (extend x) = synth T (extend x) := by
    refine Finset.sum_subset h ?_
    intro i _ hi
    simp [LatticeCharge.sectionField,extend,idx,hi]
  rw [field,field,extend_embedCoord,metricField,metricField,e]

/-- The continuous linear map used to restrict a chart to fewer modes. -/
def embed (h : S ⊆ T) : Input S →L[ℝ] Input T :=
  (lengthAngle S).prod (((embedCoord h).comp (xAngle S)).prod
    ((embedCoord h).comp (pAngle S)))

theorem embed_apply (h : S ⊆ T) (d : Input S) :
    embed h d = (d.1,embedCoord h d.2.1,embedCoord h d.2.2) := rfl

@[simp] theorem embed_base (h : S ⊆ T) (s : ℝ) :
    embed h (s,0,0) = (s,0,0) := by rw [embed_apply]; simp

@[simp] theorem embed_refl (d : Input S) :
    embed (Finset.Subset.refl S) d = d := by
  rw [embed_apply]
  exact Prod.ext rfl (Prod.ext (funext fun i => funext fun b => embedCoord_at _ _ i b)
    (funext fun i => funext fun b => embedCoord_at _ _ i b))

@[simp] theorem embed_trans (h : S ⊆ T) (k : T ⊆ U) (d : Input S) :
    embed k (embed h d) = embed (h.trans k) d := by
  have e (x : Coord S) : embedCoord k (embedCoord h x) = embedCoord (h.trans k) x := by
    funext i b
    exact congrFun (extend_embedCoord h x) (idx i.val b)
  simp only [embed_apply,e]

theorem embed_injective (h : S ⊆ T) : Function.Injective (embed h) := by
  have he : Function.Injective (embedCoord h) := by
    intro x y e
    funext i b
    rw [← embedCoord_at h x i b,e,embedCoord_at]
  intro d d' e
  have es := congrArg Prod.fst e
  have ex := congrArg (fun z => z.2.1) e
  have ep := congrArg (fun z => z.2.2) e
  exact Prod.ext es (Prod.ext (he ex) (he ep))

private theorem coord_lt_iff (h : S ⊆ T) (x : Coord S) {t : ℝ} (ht : 0 < t) :
    (∀ i b, |embedCoord h x i b| < t) ↔ ∀ i b, |x i b| < t := by
  constructor
  · intro e i b
    rw [← embedCoord_at h x i b]
    exact e _ _
  · intro e i b
    by_cases hi : i.val ∈ S
    · rw [embedCoord_at h x ⟨i.val,hi⟩ b]
      exact e _ _
    · rwa [embedCoord_outside h x i hi b,abs_zero]

@[simp] theorem inside_embed_iff (h : S ⊆ T) {s t : ℝ} {d : Input S} :
    Inside s t (embed h d) ↔ Inside s t d := by
  constructor
  · intro e
    exact ⟨e.radius,e.scale,(coord_lt_iff h _ e.radius).mp e.x,
      (coord_lt_iff h _ e.radius).mp e.p⟩
  · intro e
    exact ⟨e.radius,e.scale,(coord_lt_iff h _ e.radius).mpr e.x,
      (coord_lt_iff h _ e.radius).mpr e.p⟩

#print axioms field_embedCoord
#print axioms embed_trans
#print axioms embed_injective
#print axioms inside_embed_iff
end ADM.Quantum.LatticeChart
