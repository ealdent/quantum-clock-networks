import ClockFlow.FluxHalf

/-! A vacant level makes the factor 1/2 sharp. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℝ}
    {W : Double I} {A : Edge I}

theorem entry_pair (h : Coupling p W) {i j : I} (ne : i ≠ j) :
    (W (i,i) (i,i)).re+(W (i,j) (i,j)).re ≤ p i := by
  have b (x : I × I) : 0 ≤ (W x x).re := by
    have t := cross_bound h.pos x x
    linarith [abs_nonneg (2*(W x x).im)]
  rw [← h.mass i]
  have u := sum_le_sum_of_subset_of_nonneg (f := fun k => (W (i,k) (i,k)).re)
    (subset_univ ({i,j} : Finset I)) (fun k _ _ => b (i,k))
  simpa [ne] using u

theorem ppt_pair (h : Coupling p W) (q : (transposeB W).PosSemidef) {i j : I}
    (ne : i ≠ j) : 2*|exchange W i j| ≤ p i + p j := by
  have a : |exchange W i j| ≤ (W (i,j) (i,j)).re + (W (j,i) (j,i)).re :=
    cross_bound h.pos (i,j) (j,i)
  have b : |exchange W i j| ≤ (W (i,i) (i,i)).re + (W (j,j) (j,j)).re :=
    cross_bound q (i,i) (j,j)
  linarith [entry_pair h ne,entry_pair h ne.symm]

theorem empty_edge (h : Coupling p W) (f : Fits W A) {k : I} (z : p k = 0)
    (i : I) : exchange W k i = 0 := by
  have b (x : I × I) : 0 ≤ (W x x).re := by
    have t := cross_bound h.pos x x
    linarith [abs_nonneg (2*(W x x).im)]
  have v := single_le_sum (f := fun j => (W (k,j) (k,j)).re)
    (fun j _ => b (k,j)) (mem_univ i)
  rw [h.mass,z] at v
  have a := cross_bound h.pos (k,i) (i,k)
  have e : W (i,k) (i,k) = W (k,i) (k,i) := symmetry h.pos.isHermitian f (i,k)
  rw [e] at a
  apply abs_nonpos_iff.mp
  exact a.trans (by linarith)

theorem empty_ppt [Nonempty I] (h : Coupling p W) (q : (transposeB W).PosSemidef)
    (f : Fits W A) (s : Skew A) {k i j : I} (z : p k = 0) (n : i ≠ j) :
    2*|curl A k i j| ≤ p i + p j := by
  obtain ⟨g,a⟩ := gap h.pos.isHermitian f s
  have e : exchange W i j = curl A k i j := by
    have u := empty_edge h f z i
    have v := empty_edge h f z j
    rw [a] at u v
    rw [a,curl,s k j]
    linarith
  rw [← e]
  exact ppt_pair h q n

namespace Boundary

def p₀ : Three → ℝ := ![0,1/2,1/2]
def E₀ : Three → ℝ := ![0,-1,1]
def A₀ := area p₀ E₀

theorem whole : Feasible p₀ A₀ := by
  apply (three_test (area_skew p₀ E₀) (by intro i; fin_cases i <;> norm_num [p₀])).mpr
  norm_num [Capacity,p₀,E₀,curl,area,Example.last]

theorem tight (t : ℝ) (V : Double Three) (h : Coupling p₀ V)
    (q : (transposeB V).PosSemidef) (f : Fits V (scale t A₀)) : |t| ≤ 1/2 := by
  have g := empty_ppt h q f (scaled_skew (area_skew _ _) t) (k := 0)
    (show p₀ 0 = 0 from rfl) (show (1:Three) ≠ 2 by decide)
  have a : curl (scale t A₀) 0 1 2 = t := by norm_num [curl,scale,A₀,area,p₀,E₀,Example.last]
  rw [a] at g
  norm_num [p₀,Example.last] at g
  linarith

end Boundary
end ClockFlow.Flux.Record
