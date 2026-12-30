import GowdySingleRing

/-! # One normalized physical product with finitely many excited harmonics

Every untested site, including every other excited ring, is invariant
under its own rotations. Consequently inserting an unnormalized coherent
orbit at one site costs only the normalization of that site.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


def rings (S : Finset ℕ) (r : ℝ) : Word Position₂.h :=
  ⟨fun i => if i ∈ S then ringState r else vacuum₂, S.sup id + 1, fun i hi =>
    if_neg (show i ∉ S by
      intro hm
      have h : i ≤ S.sup id := Finset.le_sup (f := id) hm
      omega)⟩

theorem active {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) (r : ℝ) :
    (rings S r).val i = ringState r := if_pos hi

theorem inactive {S : Finset ℕ} {i : ℕ} (hi : i ∉ S) (r : ℝ) :
    (rings S r).val i = vacuum₂ := if_neg hi

theorem rings_fixed (S : Finset ℕ) (r θ : ℝ) (i : ℕ) :
    R θ ((rings S r).val i) = (rings S r).val i := by
  by_cases hi : i ∈ S
  · rw [active hi,ring_fixed]
  · rw [inactive hi,R_vacuum]

theorem rings_unit (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (i : ℕ) :
    ‖(rings S r).val i‖ = 1 := by
  by_cases hi : i ∈ S
  · rw [active hi,ring_unit hr]
  · rw [inactive hi,vacuum₂_norm]

theorem rings_rotate (S : Finset ℕ) (r : ℝ) (θ : ℕ → ℝ) :
    rotate θ (ket (rings S r)) = ket (rings S r) := by
  rw [rotate_ket]
  exact congrArg ket (Subtype.ext (funext fun i => rings_fixed S r (θ i) i))

/-- The preparation depends only on the list of harmonics and launch amplitude. -/
def prepared (S : Finset ℕ) (r : ℝ) : fixed :=
  ⟨ket (rings S r),fun θ => rings_rotate S r (angles θ)⟩

theorem prepared_unit (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ‖prepared S r‖ = 1 := by
  let f := rings S r
  have h : ⟪ket f,ket f⟫_ℂ = 1 := by
    rw [inner_ket f f (after_level f) (after_level f)]
    refine Finset.prod_eq_one ?_
    intro j _
    rw [inner_self_eq_norm_sq_to_K]
    simp only [f,rings_unit S hr]
    norm_num
  have hp := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ket f)
  rw [h] at hp
  change ‖ket f‖ ^ 2 = 1 at hp
  change ‖ket f‖ = 1
  nlinarith only [hp,norm_nonneg (ket f)]

def output (S : Finset ℕ) (r : ℝ) (z : Point) : fixed :=
  Physical.evolve z.1 z.2 (prepared S r)

theorem output_unit (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (z : Point) :
    ‖output S r z‖ = 1 := by rw [output,LinearIsometryEquiv.norm_map,prepared_unit S hr]

theorem ring_slot_unit (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (i : ℕ) (x : H₂) :
    ‖slot (rings S r) i x‖ = ‖x‖ := by
  have h := norm_fill (rings S r) i ((rings S r).val i)
  rw [fill_self,rings_unit S hr,mul_one] at h
  rw [slot_apply,norm_fill,← h,show ‖ket (rings S r)‖ = 1 from prepared_unit S hr,one_mul]

theorem rotate_ring_slot (S : Finset ℕ) (r : ℝ) (i : ℕ) (θ : ℕ → ℝ) (x : H₂) :
    rotate θ (slot (rings S r) i x) = slot (rings S r) i (R (θ i) x) := by
  rw [slot_apply,rotate_ket,slot_apply]
  apply congrArg ket
  apply Subtype.ext
  funext j
  change R (θ j) (if j = i then x else (rings S r).val j) =
    if j = i then R (θ i) x else (rings S r).val j
  by_cases h : j = i
  · subst j; simp
  · rw [if_neg h,if_neg h,rings_fixed]

abbrev P : Sector →L[ℂ] fixed := fixed.orthogonalProjection

theorem project_shift (θ : ℝ) (x : Sector) : P (shift θ x) = P x := by
  apply ext_inner_right ℂ
  intro v
  rw [P,Submodule.inner_orthogonalProjection_eq_of_mem_right,
    Submodule.inner_orthogonalProjection_eq_of_mem_right]
  have h := (shift θ).inner_map_map x v.val
  rw [v.property θ] at h
  exact h

/-- Single-site insertion in the propagated vector. -/
def insertAt (S : Finset ℕ) (r : ℝ) (z : Point) (i : ℕ) : H₂ →L[ℂ] Sector :=
  (evolution z.1 z.2).toContinuousLinearEquiv.toContinuousLinearMap.comp (slot (rings S r) i)

theorem insertAt_apply (S : Finset ℕ) (r : ℝ) (z : Point) (i : ℕ) (v : H₂) :
    insertAt S r z i v = evolution z.1 z.2 (slot (rings S r) i v) := rfl

theorem insertAt_norm (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (z : Point) (i : ℕ) (v : H₂) :
    ‖insertAt S r z i v‖ = ‖v‖ := by
  rw [insertAt_apply,LinearIsometryEquiv.norm_map,ring_slot_unit S hr]

theorem insertAt_radial {S : Finset ℕ} (r : ℝ) (z : Point) {i : ℕ} (hi : i ∈ S)
    (hr : 1 ≤ r) : insertAt S r z i (radial r) = (‖radial r‖:ℂ) • (output S r z).val := by
  have h : radial r = (‖radial r‖:ℂ) • (rings S r).val i := by
    rw [active hi,ringState,Complex.coe_smul,smul_inv_smul₀ (radial_pos hr).ne']
  conv_lhs => rw [h]
  rw [map_smul,insertAt_apply,slot_self]
  rfl

theorem project_orbit (S : Finset ℕ) (r : ℝ) (z : Point) (i : ℕ) (θ : ℝ) :
    P (insertAt S r z i (orbit r θ)) = P (insertAt S r z i (coherent (axis r))) := by
  rw [insertAt_apply,insertAt_apply]
  conv_rhs => rw [← project_shift (θ/freq i),evolution_shift,shift,rotate_ring_slot]
  rw [angles,mul_div_cancel₀ _ (freq_pos i).ne']
  rfl

#print axioms prepared_unit
#print axioms project_orbit
#print axioms insertAt_radial

end ADM.Gowdy.Single
