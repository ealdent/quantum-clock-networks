import SplitWaveTest
import SplitAliasCost

/-! # The same profile at two resolutions with the same lapse and arbitrary fluctuation scale -/
noncomputable section
namespace ADM.Split.WaveTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open KernelMove (D0)
open MixTest (cost signal initial point_dual)
variable {d : ℝ} {n : ℕ}

open AliasCost (profile f)

theorem coarse (d : ℕ → ℝ) (hd : ∀ j, d j ≠ 0) (A : ℝ) :
    Tendsto (fun j => (signal (W.index j) (d j) (profile j A) (normal f)).re)
      atTop (𝓝 (A^2)) ∧
    Tendsto (fun j => (signal (W.index j) (d j) (profile j A) (Laplace.normalEdge f)).re)
      atTop (𝓝 (A^2)) := by
  simp only [(measured (hd _) _ _ _).1,(measured (hd _) _ _ _).2,Complex.ofReal_re,and_self]
  exact AliasCost.profile_limit A

theorem fine {j : ℕ} (hn : W.index j < n) (hd : d ≠ 0) (A : ℝ) :
    signal n d (profile j A) (normal f) = 0 ∧
    signal n d (profile j A) (Laplace.normalEdge f) = 0 := by
  simp only [(measured hd _ _ _).1,(measured hd _ _ _).2,AliasCost.finer hn,Complex.ofReal_zero,and_self]

theorem alias_gap (d : ℕ → ℝ) (hd : ∀ n, d n ≠ 0) {A c : ℝ} (ha : |A| ≤ 1/2)
    (hc : c < A^2) :
    ∀ᶠ j in atTop, MixTest.Admissible (profile j A) f ∧
      c < (signal (W.index j) (d (W.index j)) (profile j A) (normal f)).re ∧
      c < (signal (W.index j) (d (W.index j)) (profile j A) (Laplace.normalEdge f)).re ∧
      ∀ n, W.index j < n → signal n (d n) (profile j A) (normal f) = 0 ∧
        signal n (d n) (profile j A) (Laplace.normalEdge f) = 0 := by

  have h := coarse (fun j => d (W.index j)) (fun _ => hd _) A
  filter_upwards [h.1.eventually (lt_mem_nhds hc), h.2.eventually (lt_mem_nhds hc)] with j hj hj'
  exact ⟨AliasCost.admissible j ha,hj,hj',fun _ hn => fine hn (hd _) A⟩

#print axioms coarse
#print axioms fine
#print axioms alias_gap

end ADM.Split.WaveTest
