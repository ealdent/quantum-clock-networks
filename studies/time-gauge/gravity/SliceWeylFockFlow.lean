import SliceWeylFockRadiation

/-! # Radiative spacetime translations, covariance and the vacuum gap -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open ContinuousLinearMap
open Quantum.AntiWick (basis_left)

def flow (s : ℝ) : Pair.Op Space :=
  (evolution s ∘L incl.toContinuousLinearMap).codRestrict radiative
    (fun v => rotation_mem (timePhase s) v.property)

def spatial (x : X) : Space →ₗᵢ[ℂ] Space where
  toFun v := ⟨space x (incl v),rotation_mem (spacePhase x) v.property⟩
  map_add' v w := incl.injective (map_add (space x) (incl v) (incl w))
  map_smul' z v := incl.injective (map_smul (space x) z (incl v))
  norm_map' v := (space x).norm_map (incl v)

theorem flow_apply (t : ℝ) (x : Space) : incl (flow t x) = evolution t (incl x) := rfl

theorem spatial_apply (d : X) (x : Space) : incl (spatial d x) = space d (incl x) := rfl

theorem flow_law : GroupLaw flow where
  joint := by
    have hi : Continuous (fun p : ℝ × Space => (p.1,incl p.2)) :=
      continuous_fst.prodMk (incl.continuous.comp continuous_snd)
    exact (law.joint.comp hi).subtype_mk (fun p => (flow p.1 p.2).property)
  zero := by
    ext1 v
    apply incl.injective
    rw [one_apply,flow_apply,law.zero,one_apply]
  add t s := by
    ext1 v
    apply incl.injective
    rw [mul_apply,flow_apply,flow_apply,flow_apply,law.add,mul_apply]
  inner t x y := law.inner t (incl x) (incl y)

theorem spatial_joint : Continuous (fun p : X × Space => spatial p.1 p.2) := by
  have hi : Continuous (fun p : X × Space => (p.1,incl p.2)) :=
    continuous_fst.prodMk (incl.continuous.comp continuous_snd)
  exact (space_joint.comp hi).subtype_mk fun p => (spatial p.1 p.2).property

theorem spatial_add (x y : X) (v : Space) :
    spatial (x+y) v = spatial x (spatial y v) := incl.injective (space_add x y (incl v))

theorem spatial_zero (v : Space) : spatial 0 v = v := by
  apply incl.injective
  apply lp.ext
  funext μ
  rw [spatial_apply,space_entry,show angle (charge μ) 0 = 0 by simp [angle],
    Particles.phase_zero,one_mul]

theorem spatial_period (x : X) (i : Fin 3) (v : Space) :
    spatial (x + Pi.single i (2*π)) v = spatial x v := incl.injective (space_period x i (incl v))

theorem flow_spatial (s : ℝ) (x : X) (v : Space) :
    flow s (spatial x v) = spatial x (flow s v) := incl.injective (time_space s x (incl v))

theorem ground_fixed (t : ℝ) (x : X) :
    flow t (embed ground) = embed ground ∧ spatial x (embed ground) = embed ground :=
  ⟨incl.injective (vacuum_fixed t),incl.injective (space_vacuum x)⟩

theorem flow_energy_sum (v : ↥(GroupLaw.domain flow)) :
    HasSum (fun μ => total μ * ‖incl v.val μ‖^2) (⟪v.val,GroupLaw.energy flow v⟫_ℂ).re := by
  have hd := ((incl.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
    0 (GroupLaw.domain_deriv v)
  let w : ↥(GroupLaw.domain evolution) := ⟨incl v.val,_,hd⟩
  have h : GroupLaw.energy evolution w = incl (GroupLaw.energy flow v) := by
    rw [GroupLaw.energy_eq,GroupLaw.energy_eq,map_smul]
    exact congrArg (fun z : H => Complex.I • z) ((GroupLaw.domain_deriv w).unique hd)
  have hs := energy_sum w
  rwa [h,show w.val = incl v.val from rfl,incl.inner_map_map] at hs

theorem flow_lower : GroupLaw.Lower flow 0 := by
  intro x
  rw [zero_mul]
  exact (flow_energy_sum x).nonneg fun μ => mul_nonneg (total_nonneg μ) (sq_nonneg _)

theorem total_ge {μ : Occ} (hm : ¬HasZero μ) (h : μ ≠ 0) : 1 ≤ total μ := by
  induction μ using Multiset.induction_on with
  | empty => exact (h rfl).elim
  | cons k μ _ =>
    rw [total_cons]
    refine le_add_of_le_of_nonneg ?_ (total_nonneg _)
    have hne : (code.symm k).1 ≠ 0 := fun he => hm ⟨k,by simp,he⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    change (code.symm k).1 i ≠ 0 at hi
    have hh : 1 ≤ ((code.symm k).1 i)^2 := by
      have hpos := sq_pos_of_ne_zero hi
      omega
    have h' : (1:ℝ) ≤ ((code.symm k).1 i:ℝ)^2 := by exact_mod_cast hh
    exact Real.one_le_sqrt.mpr (h'.trans (Finset.single_le_sum
      (f:=fun j => ((code.symm k).1 j:ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))

theorem gap (v : ↥(GroupLaw.domain flow)) (hv : ⟪embed ground,v.val⟫_ℂ = 0) :
    ‖v.val‖^2 ≤ (⟪v.val,GroupLaw.energy flow v⟫_ℂ).re := by
  have h0 : incl v.val 0 = 0 := (basis_left 0 (incl v.val)).symm.trans hv
  rw [← incl.norm_map v.val]
  refine hasSum_le (fun μ => ?_) (Particles.mass_sum (incl v.val)) (flow_energy_sum v)
  by_cases hm : μ = 0
  · rw [hm,h0]; simp
  by_cases hz : HasZero μ
  · rw [show incl v.val μ = 0 from v.val.property μ hz]; simp
  exact le_mul_of_one_le_left (sq_nonneg _) (total_ge hz hm)

def translate (t : ℝ) (x : X) (v : Core) : Core :=
  ⟨flow (-t) (spatial x (embed v)),by
    change evolution (-t) (space x (j (vector v))) ∈ Particles.domain
    rw [← move_apply]
    exact (move t x (vector v)).property⟩

theorem translate_vector (t : ℝ) (x : X) (v : Core) :
    vector (translate t x v) = move t x (vector v) :=
  j.injective (move_apply t x (vector v)).symm

theorem radiation_shift (t : ℝ) (x : X) {a : Mode → ℂ}
    (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0) (v : Core) :
    flow (-t) (spatial x (embed (radiation a ha h0 v))) =
      embed (radiation (shift t x a) (shift_sum t x ha)
        (fun i => by rw [shift,h0,mul_zero]) (translate t x v)) := by
  apply incl.injective
  change evolution (-t) (space x (j (field a ha (vector v)))) =
    j (field (shift t x a) (shift_sum t x ha) (vector (translate t x v)))
  rw [translate_vector,field_shift]

#print axioms flow_law
#print axioms flow_lower
#print axioms spatial_joint
#print axioms gap
#print axioms radiation_shift
end ADM.Slice.Tidal.Fock
