import SliceFluxReciprocity

/-! # Testing a single region with the positive graph energy -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
variable {F : Data} {x : Point} {b : R}

theorem zero_smul (hb : eval x b = 0) (F : Data) : ZeroAt (b • F) x := by
  constructor <;> intro i j <;> simp [smul_eq_mul,hb]

theorem density_square (T : R) (F : Data) (b : R) :
    density T F (b^2 • F) = b^2 * density T F F := by
  rw [parity,density_gate,map_smul,dot_scale,density_gate]

theorem detect_local (h : Spacelike T) (hb : eval x b ≠ 0)
    (he : flux T F (b^2 • F) = 0) : ZeroAt F x := by
  apply detect h
  have hn : ∀ y, 0 ≤ eval y (density T F (b^2 • F)) := by
    intro y
    rw [density_square,map_mul,map_pow]
    exact mul_nonneg (sq_nonneg _) (density_nonneg h _ _)
  have hz := vanish hn he x
  rw [density_square,map_mul,map_pow] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb)

theorem flat_eval (s : ℝ) (x : Point) : eval x (flat s) = s := by
  rw [flat,map_smul,map_one,smul_eq_mul,mul_one]

#print axioms zero_smul
#print axioms density_square
#print axioms detect_local
#print axioms flat_eval

end ADM.Slice.GraphFlux
