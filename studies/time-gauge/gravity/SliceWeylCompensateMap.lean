import SliceWeylCompensateAxes

/-! # Isometric encoding into the translation-invariant gravitational space -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

def packed (x : ↥Payload) : Occ → ℂ :=
  Function.extend packOcc (fun μ => incl (keep x) μ.val) 0

theorem packed_coeff (x : ↥Payload) {μ : Occ} (hm : AxisFree μ) :
    packed x (dress μ) = incl (keep x) μ :=
  packOcc_injective.extend_apply _ (0:Occ → ℂ) ⟨μ,hm⟩

theorem packed_zero (x : ↥Payload) {μ : Occ} (hm : μ ∉ range packOcc) :
    packed x μ = 0 :=
  Function.extend_apply' (f:=packOcc) (fun ν => incl (keep x) ν.val) (0:Occ → ℂ) μ hm

theorem payload_sum (x : ↥Payload) :
    HasSum (fun μ : {μ : Occ // AxisFree μ} => ‖incl (keep x) μ.val‖^2) (‖x‖^2) := by
  have h := Particles.mass_sum (incl (keep x))
  rw [incl.norm_map,keep.norm_map] at h
  refine (Subtype.val_injective (p:=AxisFree) |>.hasSum_iff (f:=fun μ => ‖incl (keep x) μ‖^2)
    fun μ hm => ?_).mpr h
  change ‖incl (keep x) μ‖^2 = 0
  rw [payload_zero x (fun hh => hm ⟨⟨μ,hh⟩,rfl⟩),norm_zero]
  norm_num

theorem packed_sum (x : ↥Payload) : HasSum (fun μ => ‖packed x μ‖^2) (‖x‖^2) := by
  refine (packOcc_injective.hasSum_iff fun μ hm => ?_).mp
    ((payload_sum x).congr_fun fun μ => ?_)
  · rw [packed_zero x hm,norm_zero]; norm_num
  · rw [Function.comp_apply,packOcc,packed_coeff x μ.property]

private def pushRef : ↥Payload →ₗᵢ[ℂ] H where
  toFun x := ⟨packed x,memℓp_gen (by simpa using (packed_sum x).summable)⟩
  map_add' x y := by
    apply lp.ext
    funext μ
    change packed (x+y) μ = packed x μ + packed y μ
    by_cases h : μ ∈ range packOcc
    · obtain ⟨ν,rfl⟩ := h
      rw [packOcc,packed_coeff _ ν.property,packed_coeff _ ν.property,packed_coeff _ ν.property]
      rfl
    · rw [packed_zero _ h,packed_zero _ h,packed_zero _ h,zero_add]
  map_smul' c x := by
    apply lp.ext
    funext μ
    change packed (c • x) μ = c • packed x μ
    by_cases h : μ ∈ range packOcc
    · obtain ⟨ν,rfl⟩ := h
      rw [packOcc,packed_coeff _ ν.property,packed_coeff _ ν.property]
      rfl
    · rw [packed_zero _ h,packed_zero _ h,smul_zero]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((Particles.mass_sum _).unique (packed_sum x))

def compensate : ↥Payload →ₗᵢ[ℂ] Space where
  toFun x := ⟨pushRef x,fun _ hm => packed_zero x (by
    rintro ⟨μ,rfl⟩
    exact dress_noZero μ.property hm)⟩
  map_add' x y := incl.injective (map_add pushRef x y)
  map_smul' c x := incl.injective (map_smul pushRef c x)
  norm_map' x := pushRef.norm_map x

theorem compensate_coeff (x : ↥Payload) {μ : Occ} (hm : AxisFree μ) :
    incl (compensate x) (dress μ) = incl (keep x) μ := packed_coeff x hm

theorem compensate_zero (x : ↥Payload) {μ : Occ} (hm : μ ∉ range packOcc) :
    incl (compensate x) μ = 0 := packed_zero x hm

theorem compensate_neutral (x : ↥Payload) : toAmbient (compensate x) ∈ neutral := by
  apply (ambient_neutral_iff _).mpr
  intro d
  apply incl.injective
  apply lp.ext
  funext μ
  rw [spatial_apply,space_entry]
  by_cases h : μ ∈ range packOcc
  · obtain ⟨ν,rfl⟩ := h
    rw [packOcc,dress_charge,show angle 0 d = 0 by simp [angle],Particles.phase_zero,one_mul]
  rw [compensate_zero x h,mul_zero]

/-- The image contains no homogeneous shear excitations or extra species. -/
def physical : ↥Payload →ₗᵢ[ℂ] ↥neutral where
  toFun v := ⟨toAmbient (compensate v),compensate_neutral v⟩
  map_add' x y := Subtype.ext (map_add (toAmbient.comp compensate) x y)
  map_smul' c x := Subtype.ext (map_smul (toAmbient.comp compensate) c x)
  norm_map' x := (toAmbient.comp compensate).norm_map x

theorem physical_apply (x : ↥Payload) : (physical x).val = toAmbient (compensate x) := rfl

theorem compensate_ground : compensate (port payloadGround) = embed ground := by
  apply incl.injective
  apply lp.ext
  funext μ
  change incl (compensate (port payloadGround)) μ = Particles.j (Particles.ket 0) μ
  rw [Particles.ket_coeff]
  by_cases h : μ ∈ range packOcc
  · obtain ⟨ν,rfl⟩ := h
    have he : packOcc ν = 0 ↔ ν.val = 0 := by
      constructor
      · intro hh
        exact congrArg Subtype.val
          (packOcc_injective (a₂:=⟨0,axisFree_zero⟩) (hh.trans dress_zero.symm))
      · intro hh
        rw [packOcc,hh,dress_zero]
    simp only [he]
    rw [packOcc,compensate_coeff _ ν.property]
    exact Particles.ket_coeff 0 ν.val
  rw [compensate_zero _ h,if_neg (fun he => h ⟨⟨0,axisFree_zero⟩,dress_zero.trans he.symm⟩)]

theorem physical_ground :
    physical (port payloadGround) = Quantum.AntiWick.Infinite.vacuum := by
  apply Subtype.ext
  rw [physical_apply,compensate_ground,toAmbient_vacuum]

#print axioms compensate_coeff
#print axioms compensate_neutral
#print axioms physical
#print axioms physical_ground
end ADM.Slice.Tidal.Fock
