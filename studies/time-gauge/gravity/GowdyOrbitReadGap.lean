import GowdyOrbitReadBase

/-! # Uniform separation with finitely many modes -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Gowdy.UV Gowdy.ArealLabel Gowdy.OrbitPack
open Real (cos sin)
open scoped ContDiff InnerProductSpace
variable {X Y X' Y' : ℕ → ℝ} {u v : ℝ → ℝ} {s : ℝ}

open OrbitGauge (Matches)
variable {S T : Finset ℕ}

theorem dist_cont (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) :
    Continuous (distanceSq S X Y X' Y') := by
  unfold distanceSq
  fun_prop

/-- The circle is compact and adding modes cannot decrease the squared distance. -/
theorem finite_gap (h : ¬ Related X Y X' Y') :
    ∃ S : Finset ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ T : Finset ℕ, S ⊆ T →
      ∀ θ : ℝ, ε ≤ distanceSq T X Y X' Y' θ := by
  let K := Set.Icc (0:ℝ) (2*Real.pi)
  let U := fun S : Finset ℕ => {θ : ℝ | 0 < distanceSq S X Y X' Y' θ}
  have hc : IsCompact K := isCompact_Icc
  have ho : ∀ S, IsOpen (U S) := fun S => isOpen_lt continuous_const (dist_cont S _ _ _ _)
  have hcov : K ⊆ ⋃ S, U S := fun θ _ => Set.mem_iUnion.mpr (detect h θ)
  have hd : Directed (· ⊆ ·) U := by
    intro S T
    refine ⟨S ∪ T,?_,?_⟩
    · exact fun θ hθ => lt_of_lt_of_le hθ (dist_mono subset_union_left _ _ _ _ θ)
    · exact fun θ hθ => lt_of_lt_of_le hθ (dist_mono subset_union_right _ _ _ _ θ)
  obtain ⟨S,hs⟩ := hc.elim_directed_cover U ho hcov hd
  have hπ : 0 < 2*Real.pi := by positivity
  have hn : K.Nonempty := ⟨0,le_rfl,hπ.le⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hn (dist_cont S X Y X' Y').continuousOn
  refine ⟨S,_,hs hx,fun T hT θ => ?_⟩
  obtain ⟨y,hy,he⟩ := (dist_period S X Y X' Y').exists_mem_Ico hπ θ 0
  rw [zero_add] at hy
  refine le_trans ?_ (dist_mono hT _ _ _ _ θ)
  rw [he]
  exact hm (show y ∈ K from ⟨hy.1,hy.2.le⟩)

theorem tail_gap (h : ¬ Related X Y X' Y') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ θ, ε ≤ distanceSq (range n) X Y X' Y' θ := by
  obtain ⟨S,ε,hε,hS⟩ := finite_gap h
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop (S.sup id + 1)] with n hn
  exact hS _ fun i hi => mem_range.mpr (lt_of_lt_of_le
    (Nat.lt_succ_of_le (le_sup (f:=id) hi)) hn)

#print axioms dist_cont
#print axioms finite_gap
#print axioms tail_gap

end ADM.Gowdy.OrbitRead
