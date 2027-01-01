import SplitTransfer

/-! # Hermitian limiting forms for real differential polynomials -/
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

open scoped ComplexConjugate
def form (e : Form κ) := Classical.choose (single e)
theorem encodes (e : Form κ) :
    Wave.Encodes scale (external (target e)) (form e) := (Classical.choose_spec (single e)).1

theorem converges (e : Form κ) : Wave.Converges (action e) (form e) :=
  (Classical.choose_spec (single e)).2

omit [Fintype κ] in
theorem wick_sym (n : ℕ) (P : Chart n κ) (u v : Grid.Poly Frequency κ) :
    Grid.gram (P.wick (system n κ) u) v = Grid.gram u (P.wick (system n κ) v) := by
  rw [←Grid.gram_symm,Block.wick, Wave.gram_sum, Wave.gram_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,Complex.conj_ofReal,Grid.gram_symm]
  exact congrArg _ ((frame (n+1)).wick_symmetric (P.w i) u v)

omit [Fintype κ] in
theorem symmetric (e : Form κ) (j : ℕ) (u v : Grid.Poly Frequency κ) :
    Grid.gram (action e j u) v = Grid.gram u (action e j v) := wick_sym _ _ u v

theorem hermitian (e : Form κ) (u v : Grid.Poly Frequency κ) :
    conj (form e v u) = form e u v := by
  apply tendsto_nhds_unique _ (converges e u v)
  refine ((Complex.continuous_conj.tendsto _).comp (converges e v u)).congr' ?_
  exact Eventually.of_forall fun j => (Grid.gram_symm _ _).trans (symmetric e j u v)

end W

#print axioms W.encodes
#print axioms W.converges
#print axioms W.wick_sym
#print axioms W.symmetric
#print axioms W.hermitian

end ADM.Split
