import SplitWaveAlias
import SplitAliasPhase

/-! # An arbitrarily small shift reverses a finite quantum response -/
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

/-- Both entries use the original generators on the jointly shifted physical inputs. -/
def readAt (j : ℕ) (d A δ : ℝ) (H : R → E) : ℂ :=
  signal (W.index j) d (translate (δ • axis 0) (profile j A))
    (H (translate (δ • axis 0) f))

theorem shifted (hd : d ≠ 0) (j : ℕ) (A δ : ℝ) :
    readAt j d A δ normal = (AliasPhase.signal j A δ : ℂ) ∧
    readAt j d A δ Laplace.normalEdge = (AliasPhase.signal j A δ : ℂ) :=
  measured hd _ _ _

theorem reverse (hd : d ≠ 0) (j : ℕ) (A δ : ℝ) :
    readAt j d A (δ + mesh (W.index j) / 2) normal = -readAt j d A δ normal ∧
    readAt j d A (δ + mesh (W.index j) / 2) Laplace.normalEdge =
      -readAt j d A δ Laplace.normalEdge := by
  simp only [(shifted hd _ _ _).1,(shifted hd _ _ _).2,AliasPhase.opposite,
    Complex.ofReal_neg,and_self]

theorem half_shift (d : ℕ → ℝ) (hd : ∀ j, d j ≠ 0) (A : ℝ) :
    Tendsto (fun j => mesh (W.index j) / 2) atTop (𝓝 0) ∧
    Tendsto (fun j => (readAt j (d j) A (mesh (W.index j)/2) normal).re)
      atTop (𝓝 (-(A^2))) ∧
    Tendsto (fun j => (readAt j (d j) A (mesh (W.index j)/2) Laplace.normalEdge).re)
      atTop (𝓝 (-(A^2))) := by
  refine ⟨?_,?_⟩
  · simpa using (mesh_zero.comp W.index_top).div_const 2
  simp only [(shifted (hd _) _ _ _).1,(shifted (hd _) _ _ _).2,
    AliasPhase.half_cell,Complex.ofReal_re,and_self]
  exact (AliasCost.profile_limit A).neg

#print axioms shifted
#print axioms reverse
#print axioms half_shift

end ADM.Split.WaveTest
