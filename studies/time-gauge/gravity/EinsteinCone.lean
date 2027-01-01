import EinsteinConeGrid

/-! # Six-dimensional shells of physical three-graviton channels

Every positive integer scale supplies a finite family with distinct
support labels. The supports themselves can share individual sites.
No angular lattice thinning or continuous choice of basis is used.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open TorusSpace LatticeTT EinsteinVertex Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1800000
open Flow.DeSitter.Torus
open TensorForm (Forward forward_ne Ray)

theorem rich :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ n : ℕ, 0 < n → ∃ s : Finset Triad,
      Set.InjOn (fun g : Triad => g.support) ↑s ∧ C*(n:ℝ)^6 ≤ s.card ∧
      ∀ g ∈ s, Good n g := by
  classical
  obtain ⟨ε,he,h⟩ := grid
  let C := min 1 ((ε/2)^6)
  refine ⟨C,lt_min one_pos (by positivity),min_le_left _ _,fun n hn => ?_⟩
  obtain ⟨f,hf,hg⟩ := h n hn
  have inj : Function.Injective f := fun _ _ e => hf (congrArg Triad.support e)
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg f (hf e)
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,grid_card,Nat.cast_pow]
    have hw : (ε/2)*n ≤ (width ε n : ℝ) := by
      rw [width,Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    calc
      _ ≤ (ε/2)^6 * (n:ℝ)^6 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ((ε/2) * (n:ℝ))^6 := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hw _
  · intro g hmem
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hmem
    exact hg z

theorem lower :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ s : Finset Triad,
      Set.InjOn (fun g : Triad => g.support) ↑s ∧ C*(n:ℝ)^6 ≤ s.card ∧
      ∀ g ∈ s, (n:ℝ) ≤ (frequencies g).sum ∧ (frequencies g).sum ≤ 100*n ∧
        C*(n:ℝ) ≤ (frequencies g).x ∧ C*n ≤ (frequencies g).y ∧
        C*n ≤ (frequencies g).z ∧ C*(n:ℝ)^2 ≤ |V g| := by
  obtain ⟨C,hC,h₁,h⟩ := rich
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨s,hi,hs,hg⟩ := h n hn
  exact ⟨s,hi,hs,fun g he => (hg g he).bounds (Nat.cast_pos.mpr hn) h₁⟩

#print axioms rich
#print axioms lower

end ADM.Quantum.HJ.TensorCubic.Shell
