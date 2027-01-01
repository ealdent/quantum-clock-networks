import LatticeExactVolume

/-! # Fourier calculus for all the coefficients of the nonlinear vacuum equations -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter LocalHessian
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

open LatticeLift
variable {h : Tensor R} {F G : ℝ → R}

theorem taylor_cost (hf : Taylor h F) (hh : Transverse h) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ δ in 𝓝 (0:ℝ), Cost (fun s => F (amp δ s)) b := by
  change Bounded F
  induction hf with
  | fixed ha => exact Bounded.fixed ha
  | param => exact Bounded.param
  | volume => exact Bounded.volume hh
  | inverse => exact Bounded.inverse hh
  | auxiliary => exact Bounded.auxiliary hh
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | congr _ he i => exact i.congr he

#print axioms taylor_cost

end ADM.Quantum.LatticeExact
