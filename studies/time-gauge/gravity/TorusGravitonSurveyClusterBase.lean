import TorusGravitonSurveyBase
import TorusGravitonWedge

/-! # Disjoint lattice groups with separately encoded offset and row -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open LatticeCharge (Site)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

abbrev Probe := Tag × Fin 2

namespace Cluster

theorem multiple_bounds (j : Tag) : 1 ≤ multiple j ∧ multiple j ≤ 2 := by
  unfold multiple
  split <;> decide

theorem offset_bounds (j : Tag) : 0 ≤ offset j ∧ offset j ≤ 3 := by
  have h := Real.sqrt_nonneg 2
  have e : Real.sqrt 2 ≤ 3/2 := by rw [Real.sqrt_le_iff]; norm_num
  fin_cases j <;> norm_num [offset] <;> linarith

/-- Squared transverse target before rounding. -/
def transverse (n : ℕ) (j : Tag) : ℝ :=
  Real.sqrt (2 * (multiple j : ℝ) * offset j * (n:ℝ)^4)

/-- The row and tag are encoded together in the negative third coordinate,
so varying rows perturbs only a squared term of order n². -/
def point (n : ℕ) (j : Probe) (r : ℕ) : Site :=
  (⟨![((max 1 (multiple j.1 * n^4) : ℕ) : ℤ),
       (⌊transverse n j.1⌋₊ : ℤ),
       -((6*r + j.1.val + 1 : ℕ) : ℤ)],by
    left
    change (0:ℤ) < ((max 1 (multiple j.1 * n^4) : ℕ) : ℤ)
    positivity⟩,j.2)

theorem distinct {n : ℕ} {j k : Probe} {r t : ℕ} (h : point n j r = point n k t) :
    j = k ∧ r = t := by
  have he := congrArg (fun i : Site => i.1.val 2) h
  simp [point] at he
  exact ⟨Prod.ext (Fin.ext (by omega)) (congrArg (fun i : Site => i.2) h),by omega⟩

theorem injective (n : ℕ) (j : Probe) : Function.Injective (point n j) :=
  fun _ _ h => (distinct h).2

end Cluster

def group (n : ℕ) (j : Probe) : Finset Site :=
  (Finset.range n).image (Cluster.point n j)

theorem group_card (n : ℕ) (j : Probe) : (group n j).card = n := by
  rw [group,Finset.card_image_of_injective _ (Cluster.injective n j),Finset.card_range]

theorem group_mem {n : ℕ} {j : Probe} {i : Site} (hi : i ∈ group n j) :
    ∃ r < n, i = Cluster.point n j r := by
  obtain ⟨r,hr,e⟩ := Finset.mem_image.mp hi
  exact ⟨r,Finset.mem_range.mp hr,e.symm⟩

theorem group_disjoint (n : ℕ) : Pairwise (fun j l => Disjoint (group n j) (group n l)) := by
  intro j l h
  refine Finset.disjoint_left.mpr fun i hi hk => ?_
  obtain ⟨r,_,rfl⟩ := group_mem hi
  obtain ⟨t,_,he⟩ := group_mem hk
  exact h (Cluster.distinct he).1

theorem group_wedge (n m : ℕ) (j : Probe) : Disjoint (group n j) (wedge m) := by
  refine Finset.disjoint_left.mpr fun i hi hk => ?_
  obtain ⟨r,_,rfl⟩ := group_mem hi
  obtain ⟨u,_,t,_,he⟩ := wedge_mem hk
  have hz := congrArg (fun i : Site => i.1.val 2) he
  change -((6*r + j.1.val + 1 : ℕ) : ℤ) = ((m^5 + u.2 : ℕ) : ℤ) at hz
  omega

#print axioms group_card
#print axioms group_mem
#print axioms group_disjoint
#print axioms group_wedge

end ADM.Quantum.Osgood.Pair.Survey
