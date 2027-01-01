import SplitSystem
import SplitStencilPoisson

/-! # From classical stencil limits to forms on one common domain -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Filter TorusSpace
namespace W
open SplitWick.Wave.Cube (Frequency side scale frame)
variable {κ : Type} [DecidableEq κ] [Fintype κ]

def action (e : Form κ) (j : ℕ) := (grid (index j) e).wick (system (index j) κ)

def target (e : Form κ) := e.functional torusModel

theorem matrix (P : ∀ n, Chart n κ) (d : ℕ) (hd : ∀ n, (P n).Degree d)
    {L : (κ × Bool → R) → ℝ}
    (h : ∀ q, Tendsto (fun n => (P n).eval (restrict n q)) atTop (𝓝 (L q))) :
    ∃ B : Wave.Form Frequency κ, Wave.Encodes scale (external L) B ∧
      Wave.Converges (fun j => (P (index j)).wick (system (index j) κ)) B := by
  rw [← full_data]
  refine Wave.Cube.continuum (I:=fun j => (P (index j)).Idx) side Wave.Cube.side_tendsto
    (fun j => (P (index j)).terms) (fun j i => ↑((P (index j)).c i)) (fun j => (P (index j)).w)
    d (fun j => hd _) (full L) ?_
  intro q hq
  change Tendsto (fun j => sym (P (index j)) (Wave.Cube.sampled (index j+1) q)) _ _
  simp only [sym_eq,sample_eq _ _ hq,full,dif_pos hq]
  exact (Complex.continuous_ofReal.tendsto _).comp ((h (periodicData q hq)).comp index_top)

theorem single (e : Form κ) :
    ∃ B : Wave.Form Frequency κ, Wave.Encodes scale (external (target e)) B ∧
      Wave.Converges (action e) B := by
  apply matrix (fun n => grid n e) (degree e) (fun n => degree_grid n e)
  intro x
  simp only [eval_grid]
  exact (Tree.leaf e).limit x

end W

#print axioms W.matrix
#print axioms W.single

end ADM.Split
