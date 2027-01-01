import TorusCanonicalExperiment
import TorusCanonicalScale

/-! # One growing wave range that works for every compact set of physical inputs. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TwoPoint (between)
variable {s c a : ℝ} {u : Atlas s c}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (A : Finset Site) (β : ScaleTT.Frame) (r t : Reading a)

def Fits (S : ℝ → Finset Site) : Prop :=
  Tendsto S (𝓝[>] (0:ℝ)) atTop ∧ ∀ K : Set ↥neutral, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t : Reading a, ∀ x ∈ K, mismatch ρ w (S h) (atPlanck β h) r t x < ε

theorem mismatch_small (x : ↥neutral) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t : Reading a, mismatch ρ w A (atPlanck β h) r t x < ε := by
  let Y := (fun r => continuousDial s c A r x) '' Icc (-a) a
  have hY : IsCompact Y := isCompact_Icc.image (dial_continuous s c A x)
  filter_upwards [TwoPoint.hybrid_compact ρ w A hY he] with h hh β hm r t
  rw [mismatch_eq]
  exact hh β hm _ ⟨r.val,abs_le.mp r.property,rfl⟩ r t r.property t.property

/-- A single increasing range in the sense of eventual containment.
The function of h need not be monotone. -/
theorem scale_exists : ∃ S, Fits ρ w S := by
  letI := physical_countable
  obtain ⟨L,hL⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  let I := {β : ScaleTT.Frame // Pair.Matched s β} × Reading a × Reading a
  let E := fun n h (i : I) (x : ↥neutral) =>
    mismatch ρ w (L n) (atPlanck i.1.val h) i.2.1 i.2.2 x
  have hE : ∀ n x, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, E n h i x < ε := by
    intro n x ε he
    filter_upwards [mismatch_small ρ w (L n) x he] with h hh i
    exact hh _ i.1.property _ _
  obtain ⟨N,hN,he⟩ := chooseScale E (fun _ _ _ _ _ => mismatch_lip ..) hE
  refine ⟨L ∘ N,hL.comp hN,fun K hK ε hε => ?_⟩
  filter_upwards [he K hK ε hε] with h hh β hm r t x hx
  exact hh (⟨β,hm⟩,r,t) x hx

#print axioms mismatch_small
#print axioms scale_exists

end ADM.Quantum.Osgood.Quadratic.Canonical
