import GowdyVolumeSitesControl

/-! # Reduction of a commutator with the full sum to two adjacent cells

The set of incident edges has a single member when N=1. Index zero
is excluded from cell factors, so different extra probes need not commute.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSites
open VolumeGraph VolumeRotor VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200
open VolumeInfluence (comm Rate)

variable {R : Type} [NormedRing R] {N : ℕ} [NeZero N]
  {G : ZMod N × Fin 7 → R} {Z : ZMod N → R} {K V d : ℝ} {Y : R}

def Distant (G : ZMod N × Fin 7 → R) : Prop :=
  ∀ (i : ZMod N × Fin 7) (j : ZMod N), i.1 ≠ j → ∀ r : Fin 7, r ≠ 0 →
    Commute (G i) (G (j,r))

def CellControl (G : ZMod N × Fin 7 → R) (K : ℝ) (Z : ZMod N → R) (V : ℝ) : Prop :=
  ∀ (j : ZMod N) (Y : R) (d : ℝ),
    (∀ k : ZMod N, k = j ∨ k = j+1 → ∀ r : Fin 7, r ≠ 0 → Control Y d (G (k,r)) K) →
       Control Y d (Z j) V

theorem CellControl.localize (hz : CellControl G K Z V) (hK : 1 ≤ K)
    (hn : ∀ i, ‖G i‖ ≤ K) (hc : Distant G) (i : ZMod N × Fin 7) :
    comm (G i) (∑ j, Z j) = ∑ j ∈ ({i.1,i.1-1} : Finset _), comm (G i) (Z j) := by
  have he : comm (G i) (∑ j, Z j) = ∑ j, comm (G i) (Z j) := by
    simp only [VolumeInfluence.comm,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [he]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ hj
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
  refine (hz j (G i) 0 ?_).zero
  intro k hk r hr
  have hne : i.1 ≠ k := by
    rintro rfl
    rcases hk with e|e
    · exact hj.1 e.symm
    exact hj.2 (eq_sub_iff_add_eq.mpr e.symm)
  refine Control.atom hK (hn _) le_rfl ?_
  rw [VolumeInfluence.comm,(hc i k hne r hr).symm.eq,sub_self,norm_zero]

theorem CellControl.force (hz : CellControl G K Z V) (hK : 1 ≤ K)
    (hn : ∀ i, ‖G i‖ ≤ K) (hc : Distant G) (hd : 0 ≤ d)
    (hY : ∀ i, ‖comm (G i) Y‖ ≤ d) (i : ZMod N × Fin 7) :
    Control Y d (comm (G i) (∑ j, Z j)) (8*K*V) := by
  have hf (k) := Control.atom hK (hn k) hd (hY k)
  have hZ (j) : Control Y d (Z j) V := hz j Y d (fun k _ r _ => hf (k,r))
  rw [hz.localize hK hn hc i,show 8*K*V = 4*K*V+4*K*V by ring]
  exact Control.pair (fun j => comm (G i) (Z j)) (fun j => (hf i).bracket (hZ j)) _ _

theorem CellControl.bound (hz : CellControl G K Z V) (hK : 1 ≤ K)
    (hn : ∀ i, ‖G i‖ ≤ K) (hc : Distant G) (i : ZMod N × Fin 7) :
    ‖comm (G i) (∑ j, Z j)‖ ≤ 8*K*V :=
  (hz.force hK hn hc (Y := 0) (le_refl (0:ℝ)) (by simp [VolumeInfluence.comm]) i).norm


#print axioms Distant
#print axioms CellControl
#print axioms CellControl.localize
#print axioms CellControl.force
#print axioms CellControl.bound
end ADM.Gowdy.VolumeSites
