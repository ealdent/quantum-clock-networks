import SplitZone
import SplitExact

/-! # All Wick contractions allowed by the split geometry -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

variable [DecidableEq κ] {x y : Site n} {l m : List (Addr n κ)}
    {F : Family (Addr n κ) A} {t : ℝ} (hc : F.C = Grid.C t)
include hc

theorem separated (h : ∀ a ∈ l, ∀ b ∈ m, a.1 ≠ b.1) : F.Apart l m := by
  intro a ha b hb
  rw [hc]
  exact ⟨Grid.C_other t (h a ha b hb),Grid.C_other t (h a ha b hb).symm⟩

theorem centers (h : x ≠ y) (hl : central x l) (hm : central y m) : F.Exact l m := by
  apply F.exact_apart
  apply separated hc
  intro a ha b hb
  rw [hl a ha,hm b hb]
  exact h

theorem center_zone (h : x ≠ y) (hl : central x l) (hm : Potential y m) : F.Exact l m := by
  by_cases he : ∃ a ∈ m, a.1 = x
  · obtain ⟨a,ha,he⟩ := he
    obtain ⟨r,hr,hz⟩ := many_cut (hm.few x h) ha he
    apply F.exact_right_cut hr
    apply separated hc
    intro c h₁ b h₂
    rw [hl c h₁]
    exact (hz b h₂).symm
  · apply F.exact_apart
    apply separated hc
    intro a ha b hb h'
    exact he ⟨b,hb,h'.symm.trans (hl a ha)⟩

theorem cold_cold (hl : cold l) (hm : cold m) : F.Exact l m := by
  apply F.exact_symmetric
  intro a ha b hb
  rw [hc]
  simp only [Grid.C,hl a ha,hm b hb,@eq_comm _ b.1 a.1,@eq_comm _ b.2.1 a.2.1]

theorem pair_ball (hn : 20 ≤ n) (hl : ApartPair l) (hm : inside x m) : F.Exact l m := by
  obtain ⟨a,b,rfl,_,_,hf⟩ := hl
  by_cases ha : Close x a.1
  · apply F.exact_head
    apply separated hc
    intro c h d hd he
    obtain rfl := List.mem_singleton.mp h
    exact no_overlap hn hf ha (he.symm ▸ hm d hd)
  · apply F.exact_left [a] b []
    apply separated hc
    intro c h d hd he
    obtain rfl := List.mem_singleton.mp h
    exact ha (he.symm ▸ hm d hd)

theorem pairs (hl : ApartPair l) (hm : ApartPair m) : F.Exact l m := by
  obtain ⟨a,b,rfl,ha,hb,_⟩ := hl
  obtain ⟨c,d,rfl,hg,hd,_⟩ := hm
  apply F.exact_pair
  rw [hc]
  simp only [Grid.C,ha,hb,hg,hd,@eq_comm _ c.1 a.1,@eq_comm _ c.1 b.1,
    @eq_comm _ d.1 a.1,@eq_comm _ d.1 b.1,@eq_comm _ c.2.1 a.2.1,
    @eq_comm _ c.2.1 b.2.1,@eq_comm _ d.2.1 a.2.1,@eq_comm _ d.2.1 b.2.1]
  split_ifs <;> ring

#print axioms separated
#print axioms centers
#print axioms center_zone
#print axioms cold_cold
#print axioms pair_ball
#print axioms pairs

end ADM.Split
