import TorusCanonicalConventionBase

/-! # The phase conversion on the full radiative Hilbert space -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Convention
open scoped Real Topology ComplexConjugate InnerProductSpace Classical
open ADM.Quantum.TensorForm (Forward forward_iff forward_ne)
open ADM.Quantum.AntiWick (basis)
open ADM.Slice.WaveSharp (Momentum phase phase_add phase_norm phase_neg)
open ADM.Slice.WaveSharp.Particles (rot rot_apply rot_add rot_zero turn)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

open ADM.Quantum.AntiWick (basis_left)

/-- One signed quarter-turn per particle, including multiplicities. -/
def turns (μ : Occ) : ℝ := (μ.map fun k => quarter (code.symm k)).sum

theorem turns_cons (k : Momentum) (μ : Occ) :
    turns (k ::ₘ μ) = quarter (code.symm k) + turns μ := by
  rw [turns,Multiset.map_cons,Multiset.sum_cons,turns]

theorem turns_slots (μ : Multiset WaveMode) :
    phase (turns (slots μ)) = (μ.map fun i => factor i.2).prod := by
  induction μ using Multiset.induction_on with
  | empty => simp [slots,turns]
  | @cons i μ ih =>
    rw [show slots (i ::ₘ μ) = encode i ::ₘ slots μ by rw [slots,Multiset.map_cons,slots],
      turns_cons,phase_add,decode_encode,factor_label,ih,Multiset.map_cons,Multiset.prod_cons]

private def onSpace (φ : Occ → ℝ) : Space →ₗᵢ[ℂ] Space where
  toFun x := ⟨rot φ (incl x),rotation_mem φ x.property⟩
  map_add' x y := incl.injective (map_add (rot φ) (incl x) (incl y))
  map_smul' c x := incl.injective (map_smul (rot φ) c (incl x))
  norm_map' x := (rot φ).norm_map (incl x)

private theorem onSpace_inverse (φ : Occ → ℝ) (x : Space) :
    onSpace φ (onSpace (-φ) x) = x := by
  apply incl.injective
  change rot φ (rot (-φ) (incl x)) = incl x
  rw [← rot_add,add_neg_cancel,rot_zero]

/-- From geometric traveling-mode kets to the chart's sine-first convention. -/
def V : Space ≃ₗᵢ[ℂ] Space :=
  LinearIsometryEquiv.ofSurjective (onSpace turns)
    (fun x => ⟨onSpace (-turns) x,onSpace_inverse turns x⟩)

theorem V_apply (x : Space) : incl (V x) = rot turns (incl x) := rfl

theorem V_coeff (x : Space) (μ : Occ) :
    incl (V x) μ = phase (turns μ) * incl x μ := rfl

theorem V_slots (x : Space) (μ : Multiset WaveMode) :
    incl (V x) (slots μ) = (μ.map fun i => factor i.2).prod * incl x (slots μ) := by
  rw [V_coeff,turns_slots]

theorem V_ket (μ : Multiset WaveMode) :
    V (tower (basis WaveMode μ)) =
      (μ.map fun i => factor i.2).prod • tower (basis WaveMode μ) := by
  apply incl.injective
  apply lp.ext
  funext ν
  rw [V_coeff,map_smul,tower_basis,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    ← basis_left,orthonormal_iff_ite.mp (basis Momentum).orthonormal]
  by_cases h : ν = slots μ
  · rw [h,turns_slots]
  rw [if_neg h,mul_zero,mul_zero]

theorem V_ground : V (embed ground) = embed ground := by
  simpa only [tower_vacuum,Multiset.map_zero,Multiset.prod_zero,one_smul] using V_ket 0

theorem V_flow (t : ℝ) (x : Space) : V (flow t x) = flow t (V x) := by
  apply incl.injective
  apply lp.ext
  funext μ
  rw [V_coeff,flow_apply,evolution_coeff,flow_apply,evolution_coeff,V_coeff,mul_left_comm]

theorem V_spatial (d : X) (x : Space) : V (spatial d x) = spatial d (V x) := by
  apply incl.injective
  apply lp.ext
  funext μ
  rw [V_coeff,spatial_apply,space_entry,spatial_apply,space_entry,V_coeff,mul_left_comm]

#print axioms V_ket
#print axioms V_ground
#print axioms V_flow
#print axioms V_spatial

end ADM.Slice.Tidal.Fock.Convention
