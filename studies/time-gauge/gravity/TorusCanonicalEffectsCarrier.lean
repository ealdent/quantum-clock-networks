import TorusCanonicalEffectsRows

/-! # Positivity and linearity of the finite neutral device -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllOcc neutral End momentum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
open Fock.Convention (convert)
open Pair.Sample (Positive ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E}
  {D : Layout J} (P : Apparatus ρ w D)

theorem carrier_positive (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode))
    {B : Device} (hb : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re) :
    Positive (carrierOp J R L B).val :=
  encode_positive _ _ ((occupation_injective J R).comp Subtype.val_injective) _ hb

theorem convert_positive {B : Device} (hb : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re) (x : Fock.Space) :
    0 ≤ (⟪x,convert B x⟫_ℂ).re := by
  obtain ⟨y,rfl⟩ := Fock.Convention.V.surjective x
  rw [Fock.Convention.convert_inner]
  exact hb y

theorem encoded_positive (h : ℝ) {B : Device} (hb : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re) :
    Positive (P.encoded h B).val := carrier_positive _ _ _ (convert_positive hb)

theorem encoded_block {ι : Type*} [Fintype ι] (h : ℝ) {B : ι → ι → Device}
    (hb : BlockPos B) : BlockPos (fun i j => (P.encoded h (B i j)).val) := by
  have hB : BlockPos (fun i j => convert (B i j)) := by
    intro x
    let y (i : ι) := Fock.Convention.V.symm (x i)
    have he (i j : ι) : ⟪x i,convert (B i j) (x j)⟫_ℂ = ⟪y i,B i j (y j)⟫_ℂ := by
      simpa only [y,LinearIsometryEquiv.apply_symm_apply] using
        Fock.Convention.convert_inner (B i j) (y i) (y j)
    simp only [he]
    exact hb y
  exact encode_block _ _
    ((occupation_injective J (P.level h)).comp Subtype.val_injective) _ hB

theorem fixed_positive (h : ℝ) {B : Device} (hb : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re) :
    Positive (P.fixed h B).val :=
  Stationary.detector_pos w (P.encoded_support h B) (P.encoded_positive h hb)
    (P.schedule.disjoint h) _

theorem fixed_self (h : ℝ) {B : Device} (hb : IsSelfAdjoint B) :
    IsSelfAdjoint (P.fixed h B).val := by
  rw [isSelfAdjoint_iff,P.fixed_star,hb.star_eq]

private theorem encoded_add (h : ℝ) (B C : Device) :
    P.encoded h (B+C) = P.encoded h B + P.encoded h C := by
  have hc : convert (B+C) = convert B + convert C := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [Fock.Convention.convert_eq,ContinuousLinearMap.add_apply,map_add]
  simp only [encoded,hc,Stationary.carrierOp_letters,ContinuousLinearMap.add_apply,
    inner_add_right,add_smul,Finset.sum_add_distrib]

private theorem encoded_smul (h : ℝ) (z : ℂ) (B : Device) :
    P.encoded h (z • B) = z • P.encoded h B := by
  have hc : convert (z • B) = z • convert B := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [Fock.Convention.convert_eq,ContinuousLinearMap.smul_apply,map_smul]
  rw [encoded,hc,Stationary.carrierOp_smul]
  rfl

def fixedLinear (h : ℝ) : Device →ₗ[ℂ] End where
  toFun B := (P.fixed h B).val
  map_add' B C := by rw [fixed,encoded_add,Stationary.detector_add]; rfl
  map_smul' z B := by rw [fixed,encoded_smul,Stationary.detector_smul]; rfl

theorem fixedLinear_apply (h : ℝ) (B : Device) :
    P.fixedLinear h B = (P.fixed h B).val := rfl

#print axioms carrier_positive
#print axioms encoded_block
#print axioms fixed_positive
#print axioms fixed_self
#print axioms fixedLinear
end ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
