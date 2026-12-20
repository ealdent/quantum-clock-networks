import Formal.ClockTwoReadPoint

/-!
A populated group with fewer than twice the rank has independent rows. Interpolate each row with a product vector and superpose these solutions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwoRead
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open SumCapacity (Can)
attribute [-instance] Fintype.decidablePiFintype

variable {S T : Finset (Bool → Site d)} {X Y : Bool → Site d} {z : ℝ}


theorem axis (h : Function.Injective A) (q : r ≤ d) (b : X ∈ group A r z)
    (m : (group A r z).card < 2*r) :
    ∃ w, op (plain (band d r) Bool) w X = 1 ∧
      ∀ Y ∈ group A r z, Y ≠ X → op (plain (band d r) Bool) w Y = 0 := by
  obtain ⟨T,u,e,t⟩ := partition m b
  obtain ⟨v,g,f⟩ := point h q b true u e
  obtain ⟨w,p,l⟩ := point h q b false sdiff_subset t
  refine ⟨Batch.tensor (fun k : Bool => if k then v else w),?_,fun Y c a => ?_⟩
  · rw [tensor,g,p,mul_one]
  rw [tensor]
  by_cases d₀ : Y ∈ T
  · rw [f Y d₀,zero_mul]
  rw [l Y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨a,c⟩,d₀⟩),mul_zero]

theorem full (h : Function.Injective A) (q : r ≤ d) (m : (group A r z).card < 2*r) :
    Covers (plain (band d r) Bool) (group A r z) := by
  let S := group A r z
  choose w p b using fun x : S => axis h q x.property m
  intro v
  refine ⟨∑ x : S, v x.val • w x,fun i a => ?_⟩
  let k : S := ⟨i,a⟩
  rw [map_sum,Finset.sum_apply,sum_eq_single_of_mem k (mem_univ _)]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul,show i = k.val from rfl,p k,mul_one]
  intro j _ e
  rw [map_smul,Pi.smul_apply,b j i a (fun t => e (Subtype.ext t.symm)),smul_zero]

theorem size (h : Function.Injective A) (r : ℕ) (z : ℝ) : (group A r z).card ≤ d := by
  apply le_trans _ (show (univ : Finset (Fin d)).card ≤ d by simp)
  exact card_le_card_of_injOn (key true) (fun _ _ => mem_univ _)
    (fun _ i _ j => same i j true h)

end ClockNetwork.TwoRead
