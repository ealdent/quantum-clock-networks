import TorusReversalChartClassical
import TorusReversalBase
import TorusClipSymbol

/-! # Momentum reversal for the full clipped Hamiltonian symbol -/
noncomputable section
namespace ADM.Quantum.Reversal
open TorusAtlas (Atlas)
open TorusAtlas.Clip
open LatticeCharge (Site)
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000

private theorem sum_tau (z : Labels) (i : Site) :
    sumLabel (tau z) i = conj (sumLabel z i) := by
  simp [sumLabel,add_comm]

private theorem diff_tau (z : Labels) (i : Site) :
    diffLabel (tau z) i = -conj (diffLabel z i) := by
  simp [diffLabel,neg_sub]

variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

/-- Swapping the traveling signs cancels the conjugation sign of the sine position. -/
theorem rawQ_reverse (m : ℝ) (z : Labels) : rawQ b ρ m (tau z) = rawQ b ρ m z := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp [rawQ]
  simp [rawQ,sum_tau,diff_tau]

theorem rawP_reverse (m : ℝ) (z : Labels) : rawP b ρ m (tau z) = -rawP b ρ m z := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp [rawP]
  by_cases hj : j = 0 <;> simp [rawP,hj,sum_tau,diff_tau,neg_div]

theorem bound_neg {a : ℝ} (ha : 0 < a) (x : Slots) : bound ha (-x) = -bound ha x := by
  refine Prod.ext (funext fun i => ?_) ?_
  · change single a (-x.1 i) = -single a (x.1 i)
    simp [single,radial]
  ext i
  change TorusAtlas.Clip.pair a (-(x.2 (LatticeAtlas.site i))) i.2.2 =
    -(TorusAtlas.Clip.pair a (x.2 (LatticeAtlas.site i)) i.2.2)
  simp [TorusAtlas.Clip.pair,radial,sqLength]

theorem data_reverse {a : ℝ} (ha : 0 < a) (m r : ℝ) (z : Labels) :
    data b ρ ha m r (tau z) = reverseState (data b ρ ha m r z) := by
  rw [data,rawQ_reverse,rawP_reverse,bound_neg]
  rfl

/-- Pointwise equality for every label and every real amplitude on the shared window. -/
theorem symbol_reverse {s c a : ℝ} {u : Atlas s c} {v : Atlas s (-c)}
    (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hu : Window u a) (hv : Window v a)
    (m r : ℝ) (hr : |r-s| ≤ a) (z : Labels) :
    symbol b ρ hv m r (tau z) = symbol b ρ hu m r z := by
  have hd := hv.inside _ (data_mem b ρ hv.pos hr m (tau z))
  rw [data_reverse] at hd
  rw [symbol,symbol,data_reverse]
  exact hamiltonian_reverse (hu.inside _ (data_mem b ρ hu.pos hr m z)) hd

#print axioms rawQ_reverse
#print axioms rawP_reverse
#print axioms bound_neg
#print axioms data_reverse
#print axioms symbol_reverse
end ADM.Quantum.Reversal
