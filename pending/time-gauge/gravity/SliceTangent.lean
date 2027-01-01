import SliceTest
import SlicePlot
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Differentiating test sections along arbitrary smooth families -/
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

def vary (F : Surface → E) (A d : Surface) : E :=
  deriv (fun r => F (line A d r)) 0

def speed (Y : ℝ → Surface) (r : ℝ) : Surface :=
  fun x => deriv (fun s => Y s x) r

theorem line_speed (A d : Surface) (r : ℝ) :
    speed (line A d) r = d := by
  funext x
  simpa [speed,line_apply] using
    ((hasDerivAt_const r (A x)).add ((hasDerivAt_id' r).smul_const (d x))).deriv

theorem Test.lineHas (h : Test f S F) (hg : Good f S A) (hd : Regular S V d) :
    HasDerivAt (fun r => F (line A d r)) (vary F A d) 0 :=
  (h.along (Plot.line hg.regular hd 0) (by simpa using hg)).hasDerivAt

theorem Test.variation (h : Test f S F) (hy : Plot S Y 0) (hg : Good f S (Y 0)) :
    deriv (fun r => F (Y r)) 0 = vary F (Y 0) (speed Y 0) := by
  apply h.first hy (Plot.line hg.regular hy.velocity 0) (by simp) hg
  intro x _
  exact Eventually.of_forall fun y => congrFun (line_speed (Y 0) (speed Y 0) 0).symm y

theorem Test.germs (h : Test f S F) (hg : Good f S A)
    (hd : Regular S V d) (he : Regular S V e)
    (hdq : ∀ x ∈ S, d =ᶠ[𝓝 x] e) :
    vary F A d = vary F A e := by
  apply h.first (Plot.line hg.regular hd 0) (Plot.line hg.regular he 0)
    (by simp) (by simpa using hg)
  intro x hx
  change speed (line A d) 0 =ᶠ[𝓝 x] speed (line A e) 0
  rw [line_speed,line_speed]
  exact hdq x hx

theorem Test.speed_at (h : Test f S F) {s : ℝ} (hy : Plot S Y s)
    (hg : Good f S (Y s)) :
    HasDerivAt (fun r => F (Y r)) (vary F (Y s) (speed Y s)) s := by
  let Z := fun u : ℝ => Y (s+u)
  have hz : Plot S Z 0 := Plot.comp (g:=fun u => s+u) (Y:=Y) (by simpa using hy)
    (Eventually.of_forall fun _ => contDiffAt_const.add contDiffAt_id)
  have he : Z 0 = Y s := by simp [Z]
  have hr : speed Z 0 = speed Y s := by
    funext x
    simpa only [speed,Z,add_zero] using deriv_comp_const_add (fun v => Y v x) s 0
  have hd := h.variation hz (by rwa [he])
  rw [he,hr] at hd
  refine (h.along hy hg).hasDerivAt.congr_deriv ?_
  rw [← hd]
  simpa only [Z,add_zero] using (deriv_comp_const_add (fun v => F (Y v)) s 0).symm
#print axioms line_speed
#print axioms Test.lineHas
#print axioms Test.variation
#print axioms Test.germs
#print axioms Test.speed_at

end ADM.Slice
