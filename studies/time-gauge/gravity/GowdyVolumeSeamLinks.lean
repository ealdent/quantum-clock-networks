import GowdyVolumeSeamBase

/-! # A bound independent of the number of sites

A replacement of at most two links gives at most four terms,
including their signs. It is enough to bound a single cell, uniformly
in both of its endpoints. No bijectivity of the rewiring is needed.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSeam
open VolumeGraph (P C model)
open VolumeRotor (Space SiteOp lattice)
open VolumeProp
open VolumeInfluence (comm Rate pull)
open VolumeSites (Control)
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3200

variable {R : Type} [NormedRing R] {Y : R} {d K : ℝ}
variable {N : ℕ} [NeZero N] {next : ZMod N → ZMod N}

private theorem small_sum {ι : Type} (S : Finset ι) (hS : S.card ≤ 2)
    (f : ι → R) (hK : 0 ≤ K) (hf : ∀ i, ‖f i‖ ≤ K) :
    ‖∑ i ∈ S, f i‖ ≤ 2*K := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hK

theorem rewire_control (hn : Few next) (f : ZMod N → ZMod N → R) (hd : 0 ≤ d)
    (hf : ∀ i j, Control Y d (f i j) K) :
    Control Y d ((∑ i, f i (next i)) - ∑ i, f i (i+1)) (4*K) := by
  obtain ⟨S,hS,he⟩ := hn
  let g := fun i => f i (next i) - f i (i+1)
  have hg (i) : Control Y d (g i) (K+K) := (hf i _).sub (hf i _)
  have hK := (hg 0).nonneg
  have hs : (∑ i ∈ S, g i) = (∑ i, f i (next i)) - ∑ i, f i (i+1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    dsimp only [g]
    rw [he i hi,sub_self]
  rw [← hs,show 4*K = 2*(K+K) by ring]
  constructor
  · exact small_sum S hS g hK fun i => (hg i).norm
  have hc : comm (∑ i ∈ S, g i) Y = ∑ i ∈ S, comm (g i) Y := by
    simp only [VolumeInfluence.comm,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [hc,mul_assoc]
  exact small_sum S hS _ (mul_nonneg hK hd) fun i => (hg i).error

theorem generators_valid (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    VolumeSites.Valid N m δ η hbar (fun _ => 0) := by
  constructor
  · intro i
    simp
  all_goals intro i j _; exact Commute.zero_left _

theorem generators_size (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ)
    (i : ZMod N × Fin 7) :
    ‖generators N m δ η hbar i‖ ≤ VolumeSites.size m δ η hbar :=
  (generators_valid N m δ η hbar).size_bound i


#print axioms rewire_control
#print axioms generators_valid
#print axioms generators_size
end ADM.Gowdy.VolumeSeam
