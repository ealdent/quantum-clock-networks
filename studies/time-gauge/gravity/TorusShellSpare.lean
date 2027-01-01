import TorusShellVacant

/-! # Exact tails on modes outside a finite, exactly charge-projected preparation -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


theorem insert_vacant (x : Fock (Mode S)) {i : Site} (hi : i ∉ S) (d : Bool) :
    Vacant (Ray.insert S x) (.inr (i,d)) := by
  intro μ hm
  have h := (innerSL ℂ (basis AllMode μ)).hasSum
    ((Ray.insert S).toContinuousLinearMap.hasSum ((basis (Mode S)).hasSum_repr x))
  rw [← basis_left]
  refine h.unique ?_
  refine (hasSum_zero (α:=ℂ) (β:=Occ S)).congr_fun fun ν => ?_
  have hn : μ ≠ ν.map (embed S) := by
    intro he
    rw [he,Multiset.mem_map] at hm
    obtain ⟨j,_,hj⟩ := hm
    rcases j with g|⟨j,d'⟩
    · simp at hj
    rw [embed_wave] at hj
    exact hi ((Prod.mk.inj (Sum.inr.inj hj)).1 ▸ j.property)
  change ⟪basis AllMode μ,Ray.insert S (x ν • basis (Mode S) ν)⟫_ℂ = 0
  rw [map_smul,Ray.insert_basis,inner_smul_right,orthonormal_iff_ite.mp (basis AllMode).orthonormal,
    if_neg hn,mul_zero]

theorem Vacant.prepared {x : Space} {i : AllMode} (hv : Vacant x i) :
    Vacant (Ray.prepared x).val i := by
  intro μ hm
  by_cases hu : momentum μ = 0
  · have he : ⟪basis AllMode μ,(Ray.onto x).val⟫_ℂ = 0 := by
      change ⟪ket _ hu,Ray.onto x⟫_ℂ = 0
      rw [Ray.onto,Submodule.inner_orthogonalProjection_eq_of_mem_left]
      exact (basis_left μ x).trans (hv μ hm)
    rw [← basis_left]
    change ⟪basis AllMode μ,(‖Ray.onto x‖:ℂ)⁻¹ • (Ray.onto x).val⟫_ℂ = 0
    rw [inner_smul_right,he,mul_zero]
  exact (Ray.prepared x).property _ hu

theorem spare (t : Packet.Tile) {i : Site} (hi : i ∉ t.sectionSet) (d : Bool) (h : ℝ) :
    Vacant (t.packet h).val (.inr (i,d)) :=
  (insert_vacant _ hi d).prepared

def outside (j : AllMode) (R : ℝ) : Set Labels := {z | R < ‖z j‖}

theorem outside_meas (j : AllMode) (R : ℝ) : MeasurableSet (outside j R) :=
  measurableSet_lt measurable_const (measurable_pi_apply _).norm

theorem Vacant.tail {x : ↥neutral} (hx : ‖x‖ = 1) {j : AllMode} (hv : Vacant x.val j)
    {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) :
    (sample x h).real (outside j R) = Real.exp (-(R^2 / h)) := by
  rw [sample_real _ _ (outside_meas _ _),physical_eq _ _ (outside_meas _ _)]
  have hs := Real.sqrt_pos.mpr hh
  have he : (fun y : Labels => Real.sqrt h • y) ⁻¹' outside j R =
      {y | y j ∈ (disk (R / Real.sqrt h))ᶜ} := by
    ext y
    change R < ‖(Real.sqrt h • y) j‖ ↔ y j ∉ disk (R / Real.sqrt h)
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hs.le,mem_disk,not_le,div_lt_iff₀' hs]
  rw [he,hv.marginal (disk_meas _).compl,Submodule.norm_coe,hx,one_pow,mul_one,
    measureReal_compl (disk_meas _),disk_mass (div_nonneg hR hs.le),div_pow,Real.sq_sqrt hh.le]
  simp

#print axioms spare
#print axioms Vacant.tail

end ADM.Quantum.AntiWick.Infinite.Shell
