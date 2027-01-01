import JetWardLimitReadout
import JetWardLimitBoundary

/-!
# Regulated local normal commutators and the second moment of a proposed shift

Use Ordered.strong for norms, Ordered.readout for weak matrix elements,
and Ordered.second_zero for comparison only at the level of moments.
Collapse.cost treats a strictly weaker nested-covariance test.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {k : ℕ}

/-- Any lower bound inherited from the commutator second moment is zero.
For a target shift, take b to be its squared norm on the candidate state. -/
theorem Ordered.second_zero (hd : Off A k) (hc : Second A k)
    (hr : Lower (out A k)) (hs : FullSpatial (out A k))
    (f g : R) (w : List R) (hw : w.length = k)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      b ≤ (A n).moment f g ((A n).word w) + ε) :
    b = 0 := by
  have hl := strong hd hc hr hs f g w hw
  unfold Fades at hl
  have hv : Tendsto (fun n => (A n).moment f g ((A n).word w)) atTop (𝓝 0) := by
    simpa only [Stage.moment_sq,zero_pow (by decide : 2 ≠ (0:ℕ))] using hl.pow 2
  by_contra hn
  have hp := lt_of_le_of_ne hb (Ne.symm hn)
  obtain ⟨n,hn,hn'⟩ := ((h _ (half_pos hp)).and (hv.eventually (gt_mem_nhds (half_pos hp)))).exists
  linarith

/-- If the normal and spatial operators are represented at every stage,
the entire obstruction is detectable using just diagonal second moments. -/
theorem Ordered.represented_moments (hd : OffMoments A k) (hc : FiniteMoments A k)
    (hr : Represented A) (f g : R) (w : List R) (hw : w.length = k) :
    Tendsto (fun n => (A n).moment f g ((A n).word w)) atTop (𝓝 0) :=
  moment_limit hd hc (exchange_regular hr.smeared _ _).lower
    (square_iff.mpr (exchange_full (hr.covariant.weak (k+2)) _ _)) f g w hw

#print axioms Ordered.second_zero
#print axioms Ordered.represented_moments
end ADM.Quantum.JetWard.Regulated
