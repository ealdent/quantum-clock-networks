import Formal.ClockTrialsConfidence

/-!
Pointwise distinction becomes a common precision on compact sets of preparations. The decoder only tests compatibility with the positive branch.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddTrial
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
variable {A B J : Type} {data : A × Bool → ClockTrials.Table J} {q : B → J × ℝ} {δ : ℝ}

open ClockTrials (read)

def Apart (data : A × Bool → ClockTrials.Table J) (q : B → J × ℝ) :=
  ∀ i j, ∃ l, read q (data (i,true)) l ≠ read q (data (j,false)) l

theorem stable (h : ∀ i j, ∃ l, 2*δ < |read q (data (i,true)) l - read q (data (j,false)) l|)
    (d : 0 < δ) : ClockTrials.Stable data Prod.snd q := by
  let accept (w : B → ℝ) := ∃ i, ∀ l, |w l - read q (data (i,true)) l| ≤ δ
  refine ⟨fun w => if accept w then true else false,δ,d,?_⟩
  rintro ⟨j,_|_⟩ w u
  · refine if_neg ?_
    rintro ⟨i,p⟩
    obtain ⟨l,r⟩ := h i j
    have a := abs_le.mp (p l)
    have b := abs_le.mp (u l)
    exact r.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact if_pos ⟨j,u⟩

variable [TopologicalSpace A] [CompactSpace A]

theorem margin (w : ∀ l b, Continuous (fun a => read q (data (a,b)) l)) (h : Apart data q) :
    ∃ δ > (0:ℝ), ∀ i j, ∃ l, 2*δ < |read q (data (i,true)) l - read q (data (j,false)) l| := by
  have m : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ (Set.univ : Set (A × A)), ∃ l,
      2*t < |read q (data (z.1,true)) l - read q (data (z.2,false)) l| := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    obtain ⟨l,p⟩ := h z.1 z.2
    have c : Continuous (fun r : ℝ × A × A =>
        |read q (data (r.2.1,true)) l - read q (data (r.2.2,false)) l| - 2*r.1) :=
      (((w l true).comp continuous_snd.fst).sub
        ((w l false).comp continuous_snd.snd)).abs.sub (continuous_const.mul continuous_fst)
    have a : 0 < |read q (data (z.1,true)) l - read q (data (z.2,false)) l| - 2*0 := by
      rw [mul_zero,sub_zero]
      exact abs_pos.mpr (sub_ne_zero.mpr p)
    filter_upwards [(c.continuousAt (x := (0,z))).eventually (lt_mem_nhds a)] with r b
    exact ⟨l,sub_pos.mp b⟩
  obtain ⟨δ,v,d⟩ := ((m.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨δ,d,fun i j => v (i,j) trivial⟩

theorem compact (w : ∀ l b, Continuous (fun a => read q (data (a,b)) l)) (h : Apart data q) :
    ClockTrials.Stable data Prod.snd q := by
  obtain ⟨_,d,v⟩ := margin w h
  exact stable v d

end ClockNetwork.OddTrial
