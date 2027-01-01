import LatticeAtlasOverlap

/-! # Uniform restriction to every finite regulator in physical coefficients -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

variable {S : Finset Site}

def normalized (x : Coord S) : Coord S := fun i b => x i b / envelope (idx i.val b)

theorem extension_bound (x : Coord S) (i : Index) :
    ‖extend x i / envelope i‖ ≤ ‖normalized x‖ := by
  by_cases e : (i.1,i.2.1) ∈ S
  · let j : ↥S := ⟨(i.1,i.2.1),e⟩
    have h := (norm_le_pi_norm (normalized x j) i.2.2).trans (norm_le_pi_norm (normalized x) j)
    rw [show extend x i = x j i.2.2 from extend_at x _ e _]
    exact h
  · simp [extend,e]

def toSequence (S : Finset Site) : Coord S →L[ℝ] Sequence :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun i => extend x i / envelope i) ‖normalized x‖ (extension_bound x)
    map_add' := by
      intro x y
      ext i
      change extend (x+y) i / envelope i = extend x i / envelope i + extend y i / envelope i
      simp only [extend,Pi.add_apply]
      split <;> simp [add_div]
    map_smul' := by
      intro r x
      ext i
      change extend (r • x) i / envelope i = r * (extend x i / envelope i)
      rw [extend_scale,Pi.smul_apply,smul_eq_mul,mul_div_assoc] }

theorem toSequence_at (x : Coord S) (i : Index) :
    toSequence S x i = extend x i / envelope i := rfl

theorem toSequence_coeff (x : Coord S) : coefficient (toSequence S x) = extend x := by
  funext i
  rw [coefficient,toSequence_at,mul_div_cancel₀ _ (envelope_pos i).ne']

theorem toSequence_norm (x : Coord S) : ‖toSequence S x‖ = ‖normalized x‖ := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    (extension_bound x)) ?_
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro b
  have e := (toSequence S x).norm_coe_le_norm (idx i.val b)
  rw [toSequence_at,extend_at _ _ i.property] at e
  exact e

theorem toSequence_lt (ht : 0 < t) (x : Coord S) :
    ‖toSequence S x‖ < t ↔ ∀ i b, |x i b| < t * envelope (idx i.val b) := by
  rw [toSequence_norm,pi_norm_lt_iff ht]
  refine forall_congr' fun i => ?_
  rw [pi_norm_lt_iff ht]
  refine forall_congr' fun b => ?_
  rw [normalized,Real.norm_eq_abs,abs_div,abs_of_pos (envelope_pos _),div_lt_iff₀ (envelope_pos _)]

def includeFinite (S : Finset Site) : Input S →L[ℝ] State :=
  (lengthAngle S).prod (((toSequence S).comp (xAngle S)).prod
    ((toSequence S).comp (pAngle S)))

theorem includeFinite_apply (e : Input S) :
    includeFinite S e = (e.1,toSequence S e.2.1,toSequence S e.2.2) := rfl

@[simp] theorem includeFinite_base (S : Finset Site) (r : ℝ) :
    includeFinite S (r,0,0) = (r,0,0) := by rw [includeFinite_apply]; simp

variable (u : Atlas s c) (v : LatticeChart.Chart S t c) {e : Input S}

theorem Atlas.uniform_ball (e : Input S) :
    Ball s u.t (includeFinite S e) ↔ |Real.exp (-e.1)-Real.exp (-s)| < u.t ∧
      (∀ i b, |e.2.1 i b| < u.t * envelope (idx i.val b)) ∧
      (∀ i b, |e.2.2 i b| < u.t * envelope (idx i.val b)) := by
  rw [← toSequence_lt u.radius,← toSequence_lt u.radius]
  exact ⟨fun h => ⟨h.scale,h.x,h.p⟩,fun h => ⟨u.radius,h.1,h.2.1,h.2.2⟩⟩

theorem Atlas.restriction (h : Ball s u.t (includeFinite S e)) (hv : Inside t v.t e) :
    u.z (includeFinite S e) = v.z e ∧ u.P (includeFinite S e) = v.P e ∧
      u.Z (includeFinite S e) = v.Z e ∧ u.H (includeFinite S e) = v.H e ∧
      u.charge (includeFinite S e) = moment e :=
  u.finite v h hv rfl (toSequence_coeff _) (toSequence_coeff _)

theorem Atlas.finite_vacuum (h : Ball s u.t (includeFinite S e)) :
    LatticeExact.Vacuum c (u.z (includeFinite S e)) (u.W (includeFinite S e)) ↔ moment e = 0 := by
  have hx := u.expansionX h
  have hp := u.expansionK h
  rw [includeFinite_apply] at hx hp
  simp only [toSequence_coeff] at hx hp
  have eq : u.charge (includeFinite S e) = moment e := by
    funext j
    rw [Atlas.charge,includeFinite_apply,hx.finite,hp.finite]
    exact charge_mean _ _ _ _
  rw [u.vacuum_iff h,eq]

#print axioms Atlas.uniform_ball
#print axioms Atlas.restriction
#print axioms Atlas.finite_vacuum
end ADM.Quantum.LatticeAtlas
