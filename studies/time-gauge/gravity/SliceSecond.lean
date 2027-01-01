import SliceDelta

/-! # First variation of a moving direction and symmetry of fixed second variations -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Frame} {S : Finset X} {A : Surface} {F H : Surface → E}
  {Y Z : ℝ → Surface} {U W : Surface → Surface}
  {N M : X → ℝ} {B C : X → X}

variable {d e : Surface}

theorem Regular.affine (hd : Regular S V d) (he : Regular S V e) (r : ℝ) :
    Regular S V (d + r • e) := by
  intro x hx
  filter_upwards [hd x hx, he x hx] with _ h k
  exact h.add (k.const_smul r)

/-- Variation along a moving direction separates into a fixed-direction
second variation and the first variation of the direction itself. -/
theorem Test.expand (h : Test f S F) (hy : Plot S Y 0) (hz : Plot S Z 0)
    (hg : Good f S (Y 0)) :
    deriv (fun r => vary F (Y r) (Z r)) 0 =
      deriv (fun s => vary F (line (Y 0) (Z 0) s) (speed Y 0)) 0 +
      vary F (Y 0) (speed Z 0) := by
  rw [h.swap hy hz hg]
  have hl := Plot.line hg.regular hz.regular 0
  have h0 : Good f S (line (Y 0) (Z 0) 0) := by simpa using hg
  have hd : Regular S V (speed Y 0) := hy.velocity
  have he : Regular S V (speed Z 0) := hz.velocity
  have hh := hl.eventually_good h0
  have heq : (fun s => deriv (fun r => F (line (Y r) (Z r) s)) 0) =ᶠ[𝓝 (0:ℝ)]
      (fun s => vary F (line (Y 0) (Z 0) s) (speed Y 0) +
        s • vary F (line (Y 0) (Z 0) s) (speed Z 0)) := by
    filter_upwards [hh] with s hs
    have hq := hy.affine hz s
    refine (h.variation hq hs).trans ?_
    refine (h.germs hs hq.velocity (hd.affine he s)
      (fun _ hx => hy.affine_speed hz s hx)).trans ?_
    simpa only [one_smul] using h.linear hs hd he 1 s
  have d₁ := (h.vary_smooth hl (Plot.const 0 hd) h0).differentiableAt (by simp)
  have d₂ := (h.vary_smooth hl (Plot.const 0 he) h0).differentiableAt (by simp)
  rw [heq.deriv_eq]
  simpa only [line_zero, one_smul, zero_smul, add_zero, zero_add] using
    (d₁.hasDerivAt.add ((hasDerivAt_id' (0:ℝ)).smul d₂.hasDerivAt)).deriv

/-- Symmetry of the second variation in two fixed directions. -/
theorem Test.symmetric (h : Test f S F) (hg : Good f S A)
    (hd : Regular S V d) (he : Regular S V e) :
    deriv (fun r => vary F (line A d r) e) 0 =
      deriv (fun s => vary F (line A e s) d) 0 := by
  refine (h.swap (Plot.line hg.regular hd 0) (Plot.const 0 he)
    (by simpa using hg)).trans ?_
  have eq (r s : ℝ) : line (line A d r) e s = line (line A e s) d r := by
    simp only [line]
    abel
  simp_rw [eq]
  rfl
#print axioms Regular.affine
#print axioms Test.expand
#print axioms Test.symmetric

end ADM.Slice
