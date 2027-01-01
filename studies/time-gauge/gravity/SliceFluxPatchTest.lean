import SliceFluxSeparate

/-! # A horizontal test localized to an open, empty patch of a graph -/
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
variable {U V : R} {F G : Data} {x : Point} {b : R}

theorem dot_zero (F : Data) (x : Point) : eval x (dot F F) = 0 ↔ ZeroAt F x := by
  have he : density (flat 0) F F = dot F F := by simp [density,flat]
  rw [← he]
  exact ⟨detect (flat_space 0),fun h => h.density_zero _ _⟩

def obstruction (V : R) (s : ℝ) (F : Data) : R := (V-flat s)^2 + dot F F

theorem obstruction_zero (V : R) (s : ℝ) (F : Data) (x : Point) :
    eval x (obstruction V s F) = 0 ↔ eval x V = s ∧ ZeroAt F x := by
  rw [obstruction,map_add,map_pow,map_sub,flat_eval,← dot_zero]
  have hn : 0 ≤ eval x (dot F F) := by
    rw [dot,map_add]
    exact add_nonneg (pair_pos ..) (pair_pos ..)
  constructor
  · intro he
    have hz : (eval x V - s)^2 = 0 := by linarith [sq_nonneg (eval x V - s)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hz),by linarith⟩
  · rintro ⟨e,f⟩
    rw [e,f,sub_self]
    norm_num

theorem separate_test {s : ℝ}
    (hb : ∀ y, (∀ᶠ z in 𝓝 y, eval z b = 0) ∨
      (∀ᶠ z in 𝓝 y, eval z (obstruction V s F) = 0))
    (h : SameOn F V T) (G : Data) :
    Separates (flat s) (b^2 • G) T F V := by
  have he (y : Point) (hz : eval y b = 0) : ZeroAt (b^2 • G) y :=
    zero_smul (by rw [map_pow,hz]; norm_num) _
  constructor
  · intro y
    rcases hb y with hz|hv
    · exact .inl (hz.mono he)
    right
    exact hv.mono fun z uz =>
      (flat_eval s z).trans ((obstruction_zero V s F z).mp uz).1.symm
  · intro y hy
    refine ⟨(h y hy).value,?_⟩
    rcases hb y with hz|hv
    · exact hz.mono he
    exact False.elim (hy ((obstruction_zero V s F y).mp hv.self_of_nhds).2)

#print axioms dot_zero
#print axioms obstruction_zero
#print axioms separate_test

end ADM.Slice.GraphFlux
