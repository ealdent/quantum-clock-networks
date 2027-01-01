import TorusSharpFree
import TorusSharpSeat
import TorusSharpLadderCoeff

/-! # A physical one-mode sector over every fixed neutral spectator -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick (basis Fock)
open AntiWick.Infinite (AllMode AllOcc neutral momentum ket ket_unit vacuum)
open AntiWick.Infinite (neutral_closed basis_mem)
open Osgood (Detector Probe Spectator Tail fill fill_basis)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- Erase all quanta in the specified shear, keeping every other occupation. -/
def outside (i : Fin 5) (μ : Occ) : Tail (port i) :=
  ⟨μ.val.filter (· ≠ mode i),by intro r; simp [port,mode]⟩

theorem outside_split (i : Fin 5) (μ : Occ) :
    (Multiset.replicate (num i μ) ()).map (port i) + (outside i μ).val = μ.val := by
  rw [Multiset.map_replicate]
  change Multiset.replicate (μ.val.count (mode i)) (mode i) + μ.val.filter (· ≠ mode i) = _
  rw [← Multiset.filter_eq']
  exact Multiset.filter_add_not (· = mode i) _

private theorem momentum_insert (i : Fin 5) (ν : Multiset Unit) (m : AllOcc) :
    momentum (ν.map (port i) + m) = momentum m := by
  funext r
  have h := congrFun (seat_momentum i ν) r
  change (((ν.map (port i)).map (AntiWick.Infinite.component r)).sum) = 0 at h
  rw [momentum,Multiset.map_add,Multiset.sum_add,h,zero_add]
  rfl

theorem outside_neutral (i : Fin 5) (μ : Occ) : momentum (outside i μ).val = 0 := by
  rw [← momentum_insert i (Multiset.replicate (num i μ) ()),outside_split,μ.property]

private theorem fill_mem (i : Fin 5) (μ : Occ) (x : Fock Unit) : fill (outside i μ) x ∈ neutral := by
  have hs := (fill (outside i μ)).toContinuousLinearMap.hasSum ((basis Unit).hasSum_repr x)
  refine neutral_closed.mem_of_tendsto hs ?_
  refine Filter.Eventually.of_forall (fun s => Submodule.sum_mem _ (fun ν _ => ?_))
  change fill (outside i μ) (x ν • basis Unit ν) ∈ neutral
  rw [map_smul]
  apply Submodule.smul_mem
  change fill (outside i μ) (basis Unit ν) ∈ neutral
  rw [fill_basis]
  exact basis_mem _ ((momentum_insert _ _ _).trans (outside_neutral i μ))

/-- A single isometry for all states of the distinguished shear, with the spectator fixed. -/
def spectator (i : Fin 5) (μ : Occ) : Fock Unit →ₗᵢ[ℂ] ↥neutral where
  toLinearMap := (fill (outside i μ)).toLinearMap.codRestrict neutral (fill_mem i μ)
  norm_map' := fun x => (fill (outside i μ)).norm_map x

theorem spectator_basis (i : Fin 5) (μ : Occ) (ν : Multiset Unit) :
    (spectator i μ (basis Unit ν)).val = basis AllMode (ν.map (port i) + (outside i μ).val) :=
  fill_basis _ _

theorem spectator_number (i : Fin 5) (μ : Occ) :
    spectator i μ (number (num i μ)) = j (e μ) := by
  apply Subtype.ext
  rw [number,spectator_basis,outside_split,j_e]
  rfl

theorem spectator_succ (i : Fin 5) (μ : Occ) :
    spectator i μ (number (num i μ + 1)) = j (e (up i μ)) := by
  apply Subtype.ext
  rw [number,spectator_basis,Multiset.replicate_succ,Multiset.map_cons,
    Multiset.cons_add,outside_split,j_e]
  rfl

theorem spectator_pred (i : Fin 5) (μ : Occ) :
    spectator i μ (number (num i μ - 1)) = j (e (down i μ)) := by
  by_cases h : mode i ∈ μ.val
  · obtain ⟨ν,rfl⟩ : ∃ ν, μ = up i ν := ⟨_,(up_down _ _ h).symm⟩
    rw [num_up,Nat.add_sub_cancel,down_up]
    have he : outside i (up i ν) = outside i ν := by
      apply Subtype.ext
      exact Multiset.filter_cons_of_neg _ (not_not.mpr rfl)
    apply Subtype.ext
    rw [number,spectator_basis,he,outside_split,j_e]
    rfl
  · have he : down i μ = μ := Subtype.ext (Multiset.erase_of_notMem h)
    have hn : num i μ - 1 = num i μ := by rw [num_zero h]
    rw [he,hn,spectator_number]

#print axioms outside_neutral
#print axioms spectator_number
#print axioms spectator_succ
#print axioms spectator_pred

end ADM.Quantum.Sharp.Free
