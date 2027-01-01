import GowdyVolumeInfluenceFrame
import GowdyVolumeInfluenceGronwall

/-! # A bound on the growth of commutators

The estimate applies to an arbitrary finite family of bounded operators.
At every point in the interval we use the unitary evolution for the
Hamiltonian frozen at that point. This preserves the maximum of the
commutator norms and cancels the internal rotation in their derivatives.
The abstract result requires no continuity of the Hamiltonian.
-/
noncomputable section
namespace ADM.Gowdy.VolumeInfluence
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}


variable [Fintype ι] [Nonempty ι]

/-- A simultaneous estimate for all the test operators. The derivative
is in operator norm at the points of the unordered interval. -/
theorem abstract_growth (H A : ℝ → E →L[ℂ] E) (a b : ℝ) (X : ι → E →L[ℂ] E)
    {L B : ℝ}
    (hH : ∀ r ∈ uIcc a b, IsSelfAdjoint (H r))
    (hA : ∀ r ∈ uIcc a b, HasDerivAt A ((-Complex.I) • comm (H r) (A r)) r)
    (hL : ∀ r ∈ uIcc a b, Rate X (H r) L)
    (hB : ∀ i, ‖comm (X i) (A b)‖ ≤ B) (i : ι) :
    ‖comm (X i) (A a)‖ ≤ B * Real.exp (L * |b-a|) := by
  let F : ℝ → ι → E →L[ℂ] E := fun r j => comm (X j) (A r)
  refine (norm_le_pi_norm (F a) i).trans ?_
  refine local_gronwall (D := ι → E →L[ℂ] E) (a := a) (b := b)
    (φ := fun r => ‖F r‖) ?_ ((pi_norm_le_iff_of_nonempty _).mpr hB)
  intro r hr
  let P : Path E := ⟨fun _ => H r,continuous_const,fun _ => hH r hr⟩
  let G : ℝ → ι → E →L[ℂ] E := fun t j => frame P r t (F t j)
  let w : ι → E →L[ℂ] E := fun j => (-Complex.I) • comm (comm (X j) (H r)) (A r)
  refine ⟨G,w,?_,?_,?_⟩
  · intro t
    have he (j : ι) : ‖G t j‖ = ‖F t j‖ := frame_norm P r t _
    refine le_antisymm ((pi_norm_le_iff_of_nonempty _).mpr fun j => ?_)
      ((pi_norm_le_iff_of_nonempty _).mpr fun j => ?_)
    · exact (he j).trans_le (norm_le_pi_norm (F t) j)
    · exact (he j).symm.trans_le (norm_le_pi_norm (G t) j)
  · apply hasDerivAt_pi.mpr
    intro j
    exact frame_derivative P r (X j) (A := A) (hA r hr)
  · apply (pi_norm_le_iff_of_nonempty w).mpr
    intro j
    simp only [w,norm_smul,norm_neg,Complex.norm_I,one_mul]
    exact hL r hr (A r) ‖F r‖ (norm_nonneg _) (norm_le_pi_norm (F r)) j

/-- Influence estimate for the actual propagator, at any fixed signed
scale and for either order of the launch and arrival times. -/
theorem growth (M : Model E) (k a b : ℝ) (T : E →L[ℂ] E) (X : ι → E →L[ℂ] E)
    {L B : ℝ} (hL : ∀ r ∈ uIcc a b, Rate X (ham M k r) L)
    (hB : ∀ i, ‖comm (X i) T‖ ≤ B) (i : ι) :
    ‖comm (X i) (pull M k a b T)‖ ≤ B * Real.exp (L * |b-a|) := by
  refine abstract_growth (ham M k) (fun s => pull M k s b T) a b X
    (fun r _ => ham_sa M k r) (fun r _ => pull_derivative M k r b T) hL ?_ i
  simpa only [pull_self] using hB

#print axioms abstract_growth
#print axioms growth

end ADM.Gowdy.VolumeInfluence
