import LatticeTTBasisCoordinates

/-! An orthogonal basis of the two physical tensor polarizations on each
nonzero Fourier ray, with the normalization for real standing waves. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

variable {p : Lattice} {A B X : Tensor ℝ}

theorem expand (hp : p ≠ 0) (ha : TT p A) (hb : TT p B) (hu : pair A A = 2)
    (hv : pair B B = 2) (ho : pair A B = 0) (hx : TT p X) :
    X = (pair A X / 2) • A + (pair B X / 2) • B := by
  apply sub_eq_zero.mp
  apply complement_zero hp ha hb hu hv ho (hx.sub ((ha.scale _).add (hb.scale _)))
  · rw [pair_comm,pair_sub,pair_add,pair_mul,pair_mul,hu,ho]
    ring
  · rw [pair_comm,pair_sub,pair_add,pair_mul,pair_mul,hv,pair_comm B A,ho]
    ring

theorem pol_expand (hp : p ≠ 0) (h : TT p A) :
    A = ∑ i : Fin 2, (pair (pol p i) A / 2) • pol p i := by
  rw [Fin.sum_univ_two]
  exact expand hp (pol_tt hp 0) (pol_tt hp 1) (pol_norm hp 0) (pol_norm hp 1)
    (by rw [pol_pair hp,if_neg (by decide)]) h

structure Basis (p : Lattice) where
  A : Tensor ℝ
  B : Tensor ℝ
  ttA : TT p A
  ttB : TT p B
  normA : pair A A = 2
  normB : pair B B = 2
  ortho : pair A B = 0
  expansion : ∀ X, TT p X → X = (pair A X / 2) • A + (pair B X / 2) • B

def basis (hp : p ≠ 0) : Basis p where
  A := pol p 0
  B := pol p 1
  ttA := pol_tt hp 0
  ttB := pol_tt hp 1
  normA := pol_norm hp 0
  normB := pol_norm hp 1
  ortho := by rw [pol_pair hp,if_neg (by decide)]
  expansion X h := by simpa only [Fin.sum_univ_two] using pol_expand hp h

theorem project_expand (hp : p ≠ 0) (h : Sym A) :
    projectTT p A = ∑ i : Fin 2, (pair (pol p i) A / 2) • pol p i := by
  have e := pol_expand hp (projected hp h)
  simp_rw [test_project (pol_tt hp _)] at e
  exact e

theorem mode_expand (hp : p ≠ 0) (h : TT p A) (r : ℝ) :
    mode p A r = ∑ i : Fin 2, (pair (pol p i) A / 2) • mode p (pol p i) r := by
  have e := congrArg (fun M => mode p M r) (pol_expand hp h)
  simpa only [Fin.sum_univ_two,mode_add,mode_scale] using e

theorem pol_parseval (hp : p ≠ 0) (h : TT p A) (B : Tensor ℝ) :
    pair A B = ∑ i : Fin 2, pair (pol p i) A * pair (pol p i) B / 2 := by
  conv_lhs => rw [pol_expand hp h]
  rw [Fin.sum_univ_two,Fin.sum_univ_two,pair_comm,pair_add,pair_mul,pair_mul,
    pair_comm B (pol p 0),pair_comm B (pol p 1)]
  ring

#print axioms pol_expand
#print axioms basis
#print axioms mode_expand
#print axioms pol_parseval
end ADM.Quantum.LatticeTT
