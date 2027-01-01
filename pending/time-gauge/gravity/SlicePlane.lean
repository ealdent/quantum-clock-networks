import SliceTangent

/-! # Linearity in a surface velocity from a two-parameter plot -/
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

def plane (A d e : Surface) (p : ℝ × ℝ) := line (line A d p.1) e p.2

theorem plane_plot (hg : Good f S A) (hd : Regular S V d) (he : Regular S V e) :
    Plot S (plane A d e) (0,0) :=
  (Plot.line hg.regular hd 0).linePlot (Plot.const 0 he) 0

theorem Test.plane_has (h : Test f S F) (hg : Good f S A)
    (hd : Regular S V d) (he : Regular S V e) (b c : ℝ) :
    vary F A (b • d + c • e) =
      fderiv ℝ (fun p => F (plane A d e p)) (0,0) (b,c) := by
  have hm := (h.smooth (plane_plot hg hd he) (by simpa [plane] using hg)).differentiableAt
    (by simp)
  have hp : HasDerivAt (fun r : ℝ => (r*b,r*c)) (b,c) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const b).prodMk ((hasDerivAt_id' (0:ℝ)).mul_const c))
  have ht := hm.hasFDerivAt
  have ht' : HasFDerivAt (fun p => F (plane A d e p))
      (fderiv ℝ (fun p => F (plane A d e p)) (0,0)) ((fun r : ℝ => (r*b,r*c)) 0) := by
    simpa using ht
  have hq := (ht'.comp_hasDerivAt 0 hp).deriv
  simpa only [vary,Function.comp_def,plane,line,smul_add,smul_smul,add_assoc] using hq

theorem Test.linear (h : Test f S F) (hg : Good f S A)
    (hd : Regular S V d) (he : Regular S V e) (b c : ℝ) :
    vary F A (b • d + c • e) = b • vary F A d + c • vary F A e := by
  have h₀ := h.plane_has hg hd he 1 0
  have h₁ := h.plane_has hg hd he 0 1
  simp only [zero_smul,one_smul,add_zero,zero_add] at h₀ h₁
  rw [h.plane_has hg hd he b c,h₀,h₁,← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem Test.linear_sub (h : Test f S F) (hg : Good f S A)
    (hd : Regular S V d) (he : Regular S V e) :
    vary F A (d - e) = vary F A d - vary F A e := by
  simpa [sub_eq_add_neg] using h.linear hg hd he 1 (-1)
#print axioms plane_plot
#print axioms Test.plane_has
#print axioms Test.linear
#print axioms Test.linear_sub

end ADM.Slice
