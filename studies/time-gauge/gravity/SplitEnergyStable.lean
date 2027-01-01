import SplitEnergyGrid

/-! # Eventual exact stabilization on each fixed polynomial -/
noncomputable section
namespace ADM.SplitWick.Energy
open Grid Wave Filter Topology MvPolynomial
set_option maxHeartbeats 700000
variable {β κ : Type}

def totalCount (n : Occ β κ) : ℝ := ∑ z ∈ n.support, (n z:ℝ)
def full : Op β κ := diagonal totalCount

theorem total_nonneg (n : Occ β κ) : 0 ≤ totalCount n :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem total_pos (n : Occ β κ) (hn : n ≠ 0) : 1 ≤ totalCount n := by
  obtain ⟨k,hk⟩ := Finsupp.support_nonempty_iff.mpr hn
  have h₁ : 1 ≤ (n k : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
  exact h₁.trans (Finset.single_le_sum (f:=fun l => (n l:ℝ)) (fun _ _ => Nat.cast_nonneg _) hk)

theorem full_escape {A : ℕ → Op β κ} {B : Wave.Form β κ} (ha : Wave.Converges A B)
    (h : ¬BoundedColumn B 1) (hs : Symmetric A) :
    Tendsto (fun j => (gram 1 (double (A j) full 1)).re) atTop atBot :=
  double_escape ha h hs (fun _ => totalCount) (fun _ => total_nonneg)
    (fun _ => by simp [totalCount]) (fun _ hn => Eventually.of_forall fun _ => total_pos _ hn)

variable [Fintype κ] (T : ℕ → Finset β) (ht : ∀ k, ∀ᶠ j in atTop, k ∈ T j)
include ht
theorem count_stable (n : Occ β κ) : ∀ᶠ j in atTop, count (T j) n = totalCount n := by
  have hh : ∀ᶠ j in atTop, ∀ k ∈ n.support, k.1 ∈ T j := by
    rw [eventually_all_finset]
    exact fun k _ => ht k.1
  filter_upwards [hh] with j hj
  rw [count,Finset.sum_comm,totalCount]
  have he : n.support ⊆ (T j) ×ˢ (Finset.univ : Finset κ) :=
    fun k hk => Finset.mem_product.mpr ⟨hj k hk,Finset.mem_univ _⟩
  rw [Finset.sum_subset he (f:=fun z => (n z:ℝ))
    (fun z _ hz => by simp [Finsupp.notMem_support_iff.mp hz]),Finset.sum_product]

theorem number_stable (y : Poly β κ) : ∀ᶠ j in atTop, number (T j) y = full y := by
  have hh : ∀ᶠ j in atTop, ∀ n ∈ y.support, count (T j) n = totalCount n := by
    rw [eventually_all_finset]
    exact fun n _ => count_stable T ht n
  filter_upwards [hh] with j hj
  apply MvPolynomial.ext
  intro n
  by_cases hn : n ∈ y.support
  · rw [number,full,coeff_diagonal,coeff_diagonal,hj n hn]
  simp [number,full,coeff_diagonal,notMem_support_iff.mp hn]

#print axioms totalCount
#print axioms full
#print axioms total_nonneg
#print axioms total_pos
#print axioms full_escape
#print axioms count_stable
#print axioms number_stable
end ADM.SplitWick.Energy

namespace ADM.Split.W
open SplitWick Filter Topology
open Wave.Cube (Frequency side modes)
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem number_stabilizes (y : Grid.Poly Frequency κ) :
    ∀ᶠ j in atTop, action (probeNumber κ) j y = Energy.full y := by
  simp only [number_action]
  apply Energy.number_stable
  intro k
  filter_upwards [Wave.Cube.eventually_modes side Wave.Cube.side_tendsto {k}] with j hj
  exact hj (Finset.mem_singleton_self _)

theorem number_form (u v : Grid.Poly Frequency κ) :
    form (probeNumber κ) u v = Grid.gram u (Energy.full v) := by
  apply tendsto_nhds_unique (converges _ u v)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [number_stabilizes v] with j hj
  rw [hj]

#print axioms number_stabilizes
#print axioms number_form
end ADM.Split.W
