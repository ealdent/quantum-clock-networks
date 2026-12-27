import Formal.ClockLampPathInverse

/-!
Cutting an ordered time list at increasing real thresholds
gives a unique cumulative signal even if some intervals are
empty. A time exactly on the cut belongs to the later side.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}

def Crosses (t : A → ℝ) (g : A → Fin (n+1)) (θ : Fin n → ℝ) :=
  ∀ i j, g i < j.succ ↔ t i < θ j

omit [Fintype A] in
theorem locate (t : A → ℝ) {θ : Fin n → ℝ} (m : Monotone θ) :
    ∃ g, Crosses t g θ := by
  let S (i : A) := insert (Fin.last n) ((univ.filter (fun j => t i < θ j)).image Fin.castSucc)
  have b (i : A) : (S i).Nonempty := ⟨_,mem_insert_self ..⟩
  let g (i : A) := (S i).min' (b i)
  refine ⟨g,fun i j => ?_⟩
  constructor
  · intro h
    have f : g i ∈ S i := min'_mem _ _
    rcases mem_insert.mp f with e|e
    · exact (not_lt_of_ge (Fin.le_last _ ) (e ▸ h)).elim
    obtain ⟨k,l,d⟩ := mem_image.mp e
    rw [← d] at h
    exact (mem_filter.mp l).2.trans_le (m (Fin.castSucc_lt_succ_iff.mp h))
  intro e
  apply Fin.le_castSucc_iff.mp
  exact min'_le (S i) j.castSucc
    (mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩))

theorem partial_sum {t : A → ℝ} {θ : Fin n → ℝ} {g : A → Fin (n+1)}
    (m : Crosses t g θ) (x : A → ℝ) (j : Fin n) :
    path (collect g x) j = ∑ i ∈ univ with t i < θ j, x i := by
  rw [path,sum_filter,← sum_fiberwise univ g (fun i => if t i < θ j then x i else 0)]
  refine sum_congr rfl fun k _ => ?_
  rw [LampProfile.collect]
  by_cases f : k < j.succ
  · rw [if_pos f]
    exact sum_congr rfl fun i l => (if_pos ((m i j).mp ((mem_filter.mp l).2.symm ▸ f))).symm
  rw [if_neg f]
  symm
  exact sum_eq_zero fun i l =>
    if_neg fun y => f ((mem_filter.mp l).2 ▸ (m i j).mpr y)

end ClockNetwork.LampPath
