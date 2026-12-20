import Formal.ClockLampPathThresholds

/-!
For the boundary before each later group, take the first time
still to come, or the deadline if there is none. These bounds
are monotone even with several consecutive empty groups.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}

variable (R : Rule levels a A) (g : A → Fin (n+1))
def room (n : ℕ) (d : ℝ) := 2*d + (n:ℝ)*(2*d+1)

theorem bounds (h : Separated R g (z-room n d) (room n d)) :
    ∃ t : Fin n → ℝ, Monotone t ∧ (∀ j, t j ≤ z) ∧
    (∀ i j, g i < j.succ → R.time i+room n d < t j) ∧
    ∀ i j, j.succ ≤ g i → t j ≤ R.time i := by
  let S (j : Fin n) := insert z ((univ.filter (fun i => j.succ ≤ g i)).image R.time)
  have b (j : Fin n) : (S j).Nonempty := ⟨_,mem_insert_self ..⟩
  let t (j : Fin n) := (S j).min' (b j)
  have v (j : Fin n) : t j ∈ S j := min'_mem _ _
  have l (j : Fin n) : t j ≤ z := min'_le _ _ (mem_insert_self ..)
  have m (i : A) (j : Fin n) (u : j.succ ≤ g i) : t j ≤ R.time i :=
    min'_le (S j) (R.time i) (mem_insert_of_mem
      (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩))
  refine ⟨t,?_,l,?_,m⟩
  · intro i j e
    rcases mem_insert.mp (v j) with a'|a'
    · exact (l i).trans_eq a'.symm
    obtain ⟨k,u,d'⟩ := mem_image.mp a'
    exact (m k i (le_trans (Nat.succ_le_succ e : i.succ ≤ j.succ) (mem_filter.mp u).2)).trans_eq d'
  intro i j e
  rcases mem_insert.mp (v j) with a'|a'
  · exact (lt_sub_iff_add_lt.mp (h.1 i)).trans_eq a'.symm
  obtain ⟨k,u,r⟩ := mem_image.mp a'
  exact (h.2 i k (e.trans_le (mem_filter.mp u).2)).trans_eq r

end ClockNetwork.LampPath
