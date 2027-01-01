import SplitRepairBase

/-! # Quadratic words with one momentum and one position

No separation of the two sites is required. A nonzero Poisson contraction
removes opposite types and leaves another word of the same kind. -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick TorusSpace Finset
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM
variable {κ : Type} {n : ℕ} {l m : List (Addr n κ)}

/-- One momentum and one coordinate in either order. -/
def MixedPair (l : List (Addr n κ)) : Prop := ∃ a b, l = [a,b] ∧ a.2.2 ≠ b.2.2

private theorem orient_pair (hl : MixedPair l) :
    ∃ a b : Addr n κ, a.2.2 = true ∧ b.2.2 = false ∧ [a,b].Perm l := by
  obtain ⟨a,b,rfl,hab⟩ := hl
  by_cases ha : a.2.2 = true
  · have hf : b.2.2 = false := by
      cases hb : b.2.2 with
      | false => rfl
      | true => exact (hab (ha.trans hb.symm)).elim
    exact ⟨a,b,ha,hf,List.Perm.refl _⟩
  have hf : a.2.2 = false := by simpa using ha
  have ht : b.2.2 = true := by
    cases hb : b.2.2 with
    | false => exact (hab (hf.trans hb.symm)).elim
    | true => rfl
  exact ⟨b,a,ht,hf,List.Perm.swap _ _ _⟩

private theorem cut_pair (hl : MixedPair l) {a : Addr n κ} {r : List (Addr n κ)}
    (hr : (a,r) ∈ cuts l) : ∃ b, r = [b] ∧ a.2.2 ≠ b.2.2 := by
  obtain ⟨b,c,rfl,hbc⟩ := hl
  simp only [cuts,List.map_nil,List.map_cons,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at hr
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,rfl,hbc⟩
  exact ⟨_,rfl,hbc.symm⟩

variable [DecidableEq κ]

private theorem mixed_exact_word (hl : MixedPair l) (hm : MixedPair m) :
    (W.system n κ).Exact l m := by
  obtain ⟨a,b,ha,hb,hab⟩ := orient_pair hl
  obtain ⟨c,d,hc,hd,hcd⟩ := orient_pair hm
  refine Family.Exact.perm ?_ hab hcd
  apply Family.exact_pair
  have ht : (W.system n κ).C = Grid.C (Wave.Cube.siteScale (n+1)) := rfl
  rw [ht]
  simp only [Grid.C,ha,hb,hc,hd,@eq_comm _ c.1 a.1,@eq_comm _ c.1 b.1,
    @eq_comm _ d.1 a.1,@eq_comm _ d.1 b.1,@eq_comm _ c.2.1 a.2.1,
    @eq_comm _ c.2.1 b.2.1,@eq_comm _ d.2.1 a.2.1,@eq_comm _ d.2.1 b.2.1]
  split_ifs <;> ring

private theorem mixed_reduce (hl : MixedPair l) (hm : MixedPair m) :
    (reduce (symp n) l m).On MixedPair := by
  apply on_per
  intro a r hr
  apply on_per
  intro b s hs
  by_cases he : a.2.2 = b.2.2
  · rw [show symp n a b = 0 by simp [symp,he]]
    exact Block.on_zero _ _
  obtain ⟨c,rfl,hc⟩ := cut_pair hl hr
  obtain ⟨d,rfl,hd⟩ := cut_pair hm hs
  apply Block.on_atom
  refine ⟨c,d,rfl,?_⟩
  exact (show ∀ a b c d : Bool, a ≠ b → a ≠ c → b ≠ d → c ≠ d by decide) _ _ _ _ he hc hd

variable {P Q : Chart n κ}

theorem mixed_bracket (hp : P.On MixedPair) (hq : Q.On MixedPair) :
    (bracket (symp n) P Q).On MixedPair := by
  apply Block.on_collect
  intro i hi
  apply Block.on_collect
  intro j hj
  by_cases hz : P.c i * Q.c j = 0
  · intro k _ hk
    exact (hk (by simp [Block.scale,hz])).elim
  exact Block.On.scale _ (mixed_reduce (hp i hi (left_ne_zero_of_mul hz))
    (hq j hj (right_ne_zero_of_mul hz)))

theorem mixed_exact (hp : P.On MixedPair) (hq : Q.On MixedPair) :
    Exact (W.system n κ) P Q :=
  exact_words hp hq fun _ _ => mixed_exact_word

#print axioms MixedPair
#print axioms mixed_bracket
#print axioms mixed_exact
end ADM.Split
