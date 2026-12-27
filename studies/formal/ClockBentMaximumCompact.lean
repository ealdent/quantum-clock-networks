import Formal.ClockBentMaximumCurve

/-!
Reduce the delay to one period. The finite grid is needed only for periodicity, so the compactness argument applies to every integer-scaled spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BentMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}
open QuadraticLadder (Freq)
variable {D : ℕ}
open BandMaximum (Cross rate guarantee)
open QuadraticLadder (left bow)
variable {L : ℕ}


theorem motion {Z : Type} [Fintype Z] (A : Z → ℝ) (ρ : Mat Z) :
    Continuous (contrast A ρ) := by
  unfold ExchangeRead.contrast ExchangeRead.signal ExchangeRead.angle
  fun_prop

theorem repeats {Z : Type} [Fintype Z] {A : Z → ℝ} (ρ : Mat Z)
    (e : ∀ i, ∃ k : ℤ, (D:ℝ)*A i = k) :
    Function.Periodic (contrast A ρ) (EpochPeriod.length D) := by
  intro s
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  obtain ⟨a,u⟩ := e i
  obtain ⟨b,v⟩ := e j
  have p : angle A (s+EpochPeriod.length D) i j =
      angle A s i j + ((a-b:ℤ):ℝ)*(2*π) := by
    rw [angle,angle,EpochPeriod.length,Int.cast_sub,← u,← v]
    ring
  simp only [ExchangeRead.signal,p,sin_add_int_mul_two_pi]

theorem restrict {f : ℝ → ℝ} (u : 0 < t) (e : Function.Periodic f t) :
    Set.range f = f '' Set.Icc 0 t := by
  apply Set.Subset.antisymm _ (Set.image_subset_range _ _)
  rintro _ ⟨x,rfl⟩
  obtain ⟨n,a,_⟩ := existsUnique_sub_zsmul_mem_Ico u x 0
  refine ⟨x-n • t,⟨a.1,by simpa using a.2.le⟩,?_⟩
  simpa only [sub_add_cancel] using ((e.zsmul n) (x-n • t)).symm

theorem compact (d r : ℕ) (u : 0 < D) :
    IsCompact (Set.range (guarantee d r D)) := by
  have z : 0 < EpochPeriod.length D := by unfold EpochPeriod.length; positivity
  have e : Function.Periodic (guarantee d r D) (EpochPeriod.length D) := by
    intro s
    unfold guarantee
    rw [repeats (D:=D) (band d r) (A:=Freq d D)
      (fun i => ⟨_,QuadraticLadder.scale u i.1⟩) s]
  rw [restrict z e]
  apply isCompact_Icc.image
  exact (continuous_const.add (motion _ _)).div_const _

end ClockNetwork.BentMaximum
