import SplitEnergyParseval
import SplitTree
import SplitADMSites

/-! # The grid number probe as an actual expression in the regulator -/
noncomputable section
namespace ADM.Split.W
open SplitLimit SplitWick TorusSpace Finset Filter
open Wave.Cube (Frequency frame modes side)
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {κ : Type} {n : ℕ}

def halfSquare (a : κ × Bool) : Form κ :=
  .mul (.coeff (half R)) (.mul (.field a) (.field a))

def probeNumber (κ : Type) [Fintype κ] : Form κ :=
  Expr.total fun i : κ => .add (halfSquare (i,false)) (halfSquare (i,true))

variable [DecidableEq κ]
private theorem wick_total {α : Type} [Fintype α] (e : α → Form κ) (x : Site n) :
    (expand n (.total e) x).wick (system n κ) =
      ∑ i, (expand n (e i) x).wick (system n κ) := by
  have h (l : List α) :
      (expand n (l.foldr (fun a p => .add (e a) p) (.coeff 0)) x).wick (system n κ) =
        (l.map fun a => (expand n (e a) x).wick (system n κ)).sum := by
    induction l with
    | nil => simp [expand,sample]
    | cons _ _ ih =>
      rw [List.foldr_cons,expand,Block.wick_plus,ih,List.map_cons,List.sum_cons]
  rw [Expr.total,h,Finset.sum_map_toList]

private theorem wick_half (a : κ × Bool) (x : Site n) :
    (expand n (halfSquare a) x).wick (system n κ) =
      (1/2:ℂ) • (system n κ).W [(x,a),(x,a)] := by
  have hh : sample n (half R) x = 1/2 := (eval (node n x)).commutes _
  simp [expand,halfSquare,Block.wick,Block.prod,Block.atom,hh]

private theorem wick_sum (n : ℕ) (a : κ × Bool) :
    (((count n)⁻¹:ℝ):ℂ) • (∑ x : Site n, (system n κ).W [(x,a),(x,a)]) =
      ∑ k ∈ modes (n+1), Energy.square (k,a) := by
  rw [Complex.ofReal_inv,count,Complex.ofReal_pow,Complex.ofReal_natCast]
  exact Energy.parseval a

variable [Fintype κ]
theorem number_grid (n : ℕ) :
    (grid n (probeNumber κ)).wick (system n κ) =
      Energy.number (modes (n+1)) := by
  rw [grid,Block.wick_scale,Block.wick_collect,Energy.number_eq]
  simp only [probeNumber,wick_total,expand,Block.wick_plus,wick_half]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Energy.oscillator,Finset.sum_add_distrib,smul_add]
  rw [←Finset.smul_sum,←Finset.smul_sum,smul_comm,smul_comm _ (1/2:ℂ),
    wick_sum,wick_sum,Finset.smul_sum,Finset.smul_sum]

theorem number_action (j : ℕ) :
    action (probeNumber κ) j = Energy.number (modes (side j)) := number_grid (index j)

theorem number_divergence {A : ℕ → Grid.Op Frequency κ} {B : Wave.Form Frequency κ}
    (ha : Wave.Converges A B) (h : ¬Wave.BoundedColumn B 1) (hs : Energy.Symmetric A) :
    Tendsto (fun j => (Grid.gram 1 (Energy.double (A j) (action (probeNumber κ) j) 1)).re)
      atTop atBot := by
  simp only [number_action]
  apply Energy.number_escape ha h hs
  intro k
  filter_upwards [Wave.Cube.eventually_modes side Wave.Cube.side_tendsto {k}] with j hj
  exact hj (mem_singleton_self _)

#print axioms halfSquare
#print axioms probeNumber
#print axioms number_grid
#print axioms number_action
#print axioms number_divergence
end ADM.Split.W
