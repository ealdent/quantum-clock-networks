import TorusSymbolBound

/-! # A bounded invariant continuous test agreeing with each translation constraint on the whole chart -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open TorusAtlas (Coord Atlas Ball State)
open LatticeAtlas (envelope coefficient)
open Charge (wave axis_le_wave)
open Cost (weight_sum envelope_pair)
open Chart (canonical)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def block (t : ℝ) (j : I) (i : Site) (z : Labels) :=
  max (-cutoff t i) (min (cutoff t i) (paired z j i))

def test (t : ℝ) (j : I) (z : Labels) := ∑' i, block t j i z

theorem block_bound (t : ℝ) (j : I) (i : Site) (z : Labels) :
    ‖block t j i z‖ ≤ cutoff t i := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (neg_le_self (cutoff_nonneg t i)) (min_le_left _ _)⟩

theorem test_bound (t : ℝ) (j : I) (z : Labels) :
    |test t j z| ≤ ∑' i, cutoff t i := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (cutoff_sum t).hasSum (fun i => block_bound t j i z)

theorem test_continuous (t : ℝ) (j : I) : Continuous (test t j) := by
  refine continuous_tsum (f:=block t j) ?_ (cutoff_sum t) (block_bound t j)
  intro i
  unfold block paired
  fun_prop

theorem test_invariant (t : ℝ) (j m : I) : Invariant (component m) (test t j) := by
  intro v z
  simp only [test,block,paired,turn,norm_mul,Bargmann.phase_norm,one_mul]

theorem test_on_chart (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hd : Ball s u.t d) (j : I) :
    test u.t j (canonical b ρ d.2.1 d.2.2) = -u.charge d j := by
  apply HasSum.tsum_eq
  apply (Chart.sum b ρ u hd j).congr_fun
  intro i
  obtain ⟨h₁,h₂⟩ := abs_le.mp (controlled b ρ hd j i)
  rw [block,min_eq_right h₂,max_eq_right h₁]

theorem vacuum_zero (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hd : Ball s u.t d) (hv : LatticeExact.Vacuum c (u.z d) (u.W d)) (j : I) :
    test u.t j (canonical b ρ d.2.1 d.2.2) = 0 := by
  rw [test_on_chart b ρ hd,(u.vacuum_iff hd).mp hv,Pi.zero_apply,neg_zero]

#print axioms test_continuous
#print axioms test_invariant
#print axioms test_on_chart
#print axioms vacuum_zero

end ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
