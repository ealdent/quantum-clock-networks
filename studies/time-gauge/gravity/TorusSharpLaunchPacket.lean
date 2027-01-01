import TorusSharpLaunchPair
import TorusPacket

/-! # The shear annihilation eigenvalue survives exact neutral projection -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc Space neutral ket law matrix coeff momentum analyze)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open LatticeCharge (Site)
open TorusQuantum (Mode)
open AntiWick (basis basis_left coherent coherent_apply phi)
open AntiWick.Infinite hiding mode
open AntiWick.Infinite.Packet
open AntiWick.Infinite.Occupation (coeff_raise)
variable {S : Finset Site} {i : Fin 5} {z : ℂ}

private theorem prepared_entry (v : Space) (μ : Occ) :
    (Ray.prepared v).val μ.val = (‖Ray.onto v‖ : ℂ)⁻¹ * v μ.val := by
  have hw (w : ↥neutral) : w.val μ.val = ⟪ket μ.val μ.property,w⟫_ℂ :=
    (basis_left μ.val w.val).symm
  rw [hw,Ray.prepared,inner_smul_right]
  congr 1
  rw [Ray.onto,Submodule.inner_orthogonalProjection_eq_of_mem_left]
  exact basis_left _ _

/-- Projection does not change the shear eigenvalue, since adding a homogeneous
particle does not change the translation charge. -/
theorem projected_eigen (v : Space)
    (h : ∀ μ : AllOcc, amp (μ.count (mode i) + 1) * v (mode i ::ₘ μ) = z * v μ) :
    EigenSlot i z (Ray.prepared v) := by
  intro μ
  rw [prepared_entry,prepared_entry,mul_left_comm,up,num]
  simp only [h]
  ring

private theorem insert_zero (v : AntiWick.Fock (Mode S)) (μ : AllOcc)
    (hμ : ¬ ∃ ν : TorusQuantum.Occ S, ν.map (embed S) = μ) :
    Ray.insert S v μ = 0 := by
  rw [← basis_left]
  have hs := (innerSL ℂ (basis AllMode μ)).hasSum
    ((Ray.insert S).toContinuousLinearMap.hasSum ((basis (Mode S)).hasSum_repr v))
  refine hs.unique ?_
  refine (hasSum_zero (α:=ℂ) (β:=TorusQuantum.Occ S)).congr_fun fun ν => ?_
  change ⟪basis AllMode μ,Ray.insert S (v ν • basis (Mode S) ν)⟫_ℂ = 0
  rw [map_smul,Ray.insert_basis,inner_smul_right,orthonormal_iff_ite.mp
    (basis AllMode).orthonormal,if_neg (fun e => hμ ⟨ν,e.symm⟩),mul_zero]

private theorem finite_source (t : Mode S → ℂ) (i : Fin 5) (μ : AllOcc) :
    amp (μ.count (mode i) + 1) * Ray.insert S (coherent t) (mode i ::ₘ μ) =
      t (.inl i) * Ray.insert S (coherent t) μ := by
  by_cases he : ∃ ν : TorusQuantum.Occ S, ν.map (embed S) = μ
  · obtain ⟨ν,rfl⟩ := he
    have hc : (ν.map (embed S)).count (mode i) = ν.count (.inl i) :=
      Multiset.count_map_eq_count' (embed S) ν (embed S).injective (.inl i)
    have hEntry (ξ : TorusQuantum.Occ S) :
        Ray.insert S (coherent t) (ξ.map (embed S)) = coherent t ξ := by
      rw [← basis_left,Ray.insert_entry]
    have hu : mode i ::ₘ ν.map (embed S) = (Sum.inl i ::ₘ ν).map (embed S) :=
      (Multiset.map_cons (embed S) (.inl i) ν).symm
    rw [hc,hu,hEntry,hEntry,coherent_apply,coherent_apply,AntiWick.phi,AntiWick.phi,← coeff_finite,← coeff_finite,
      amp,Nat.cast_add,Nat.cast_one,mul_left_comm,coeff_raise,mul_left_comm]
  · have hu : ¬ ∃ ν : TorusQuantum.Occ S, ν.map (embed S) = mode i ::ₘ μ := by
      rintro ⟨ν,hν⟩
      apply he
      apply supported
      intro k hk
      have h : k ∈ ν.map (embed S) := by rw [hν]; exact Multiset.mem_cons_of_mem hk
      obtain ⟨l,_,e⟩ := Multiset.mem_map.mp h
      exact ⟨l,e⟩
    rw [insert_zero _ _ hu,insert_zero _ _ he,mul_zero,mul_zero]

theorem finite_eigen (t : Mode S → ℂ) (h : ℝ) (i : Fin 5) :
    EigenSlot i (Packet.center t h (.inl i)) (Packet.state t h) :=
  projected_eigen _ (finite_source (Packet.center t h) i)

theorem fixed_eigen (α : Labels) (ha : SquareSummable α) (h : ℝ) (i : Fin 5) :
    EigenSlot i (Fixed.label α h (mode i)) (Fixed.packet α ha h) := by
  apply projected_eigen
  intro μ
  rw [Fixed.original,Fixed.vector_coeff,Fixed.vector_coeff,amp,Nat.cast_add,Nat.cast_one,
    mul_left_comm,coeff_raise,mul_left_comm]

theorem prepared_eigen {h : ℝ} {x : ↥neutral} (hp : Prepared h x) (i : Fin 5) :
    ∃ z : ℂ, EigenSlot i z x := by
  obtain ⟨S,t,_,rfl⟩ := hp
  exact ⟨_,finite_eigen t h i⟩

#print axioms projected_eigen
#print axioms finite_eigen
#print axioms fixed_eigen
#print axioms prepared_eigen
end ADM.Quantum.Sharp.Free
