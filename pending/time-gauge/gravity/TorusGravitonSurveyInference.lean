import TorusGravitonSurveyAccuracy

/-! # Recovering both unknown endpoints and the rate from one uncalibrated state -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}
open TorusAtlas.Clip.Boundary (particles)
open Sample (ev)
open Edge (travel travel_unit)
variable {K P : Set Parameters} {B : Set Hilbert} {δ : ℝ} {p : Parameters}

namespace Apparatus
variable (A : Apparatus K)

/-- Born probability of exceeding the requested accuracy. No observation
depends on the true launch, final time or state. -/
def bad (L : Parameters × Parameters → ℝ) (h ε : ℝ) (p : Parameters) :
    Finset (Result (level h)) :=
  Finset.univ.filter fun o => ε ≤ L (A.estimate (level h) o,p)

def Inference (w : Window u a) (ρ : TorusQuantum.Width) (B : Set Hilbert)
    (P : Set Parameters) (L : Parameters × Parameters → ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B,
    ∀ β : ScaleTT.Frame, Matched s β → ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
      (scale s c,x,t) ∈ P →
        ev (travel β ρ w h x y t)
          (A.event (level h) (A.bad L h ε (scale s c,x,t))) < δ

theorem inference (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (hK : IsCompact K) (hk : ∀ p ∈ K, p.1 ≠ 0) (hP : IsCompact P) (hsub : P ⊆ K)
    {L : Parameters × Parameters → ℝ} (hc : ContinuousOn L (K ×ˢ P))
    (hz : ∀ q ∈ K, ∀ p ∈ P, q.2.1 = q.2.2 → p.2.1 = p.2.2 → L (q,p) = 0)
    (h0 : ∀ p ∈ P, L (p,p) = 0) : A.Inference w ρ B P L := by
  intro ε δ he hd
  have hc' : ∀ q ∈ K, ∀ p ∈ P, code q = code p → L (q,p) = 0 := by
    intro q hq p hp h
    rcases code_iff.mp h with rfl | ⟨hx,ht⟩
    · exact h0 q hp
    · exact hz q hq p hp hx ht
  obtain ⟨η,hη,hr⟩ := report_radius hK hk hP hsub hc hc' he
  filter_upwards [A.uniform w ρ hB hu hη hd] with h hh y hy β hm x t hx ht hp
  refine hh y hy β hm x t hx ht (hsub hp) _ ?_
  intro o ho hs
  exact not_le.mpr (hr _ (A.mem _ o) _ hp ho) (Finset.mem_filter.mp hs).2

theorem ordered (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (hK : IsCompact K) (hk : ∀ p ∈ K, p.1 ≠ 0) (hP : IsCompact P) (hsub : P ⊆ K)
    (ha : ∀ p ∈ P, p.2.1 ≠ p.2.2) :
    A.Inference w ρ B P (fun z => dist z.1 z.2) :=
  A.inference w ρ hB hu hK hk hP hsub (continuous_fst.dist continuous_snd).continuousOn
    (fun _ _ p hp _ he => (ha p hp he).elim) (fun p _ => dist_self p)

def Reports (w : Window u a) (ρ : TorusQuantum.Width) (B : Set Hilbert)
    (P : Set Parameters) (F : Parameters → ℝ) :=
  A.Inference w ρ B P (fun z => |F z.1 - F z.2|)

theorem reports (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (hK : IsCompact K) (hk : ∀ p ∈ K, p.1 ≠ 0) (hP : IsCompact P) (hsub : P ⊆ K)
    {F : Parameters → ℝ} (hc : ContinuousOn F K)
    (hz : ∀ q ∈ K, ∀ p ∈ P, q.2.1 = q.2.2 → p.2.1 = p.2.2 → F q = F p) :
    A.Reports w ρ B P F := by
  have h₁ : ContinuousOn (fun z : Parameters × Parameters => F z.1) (K ×ˢ P) :=
    hc.comp continuous_fst.continuousOn (fun _ h => h.1)
  have h₂ : ContinuousOn (fun z : Parameters × Parameters => F z.2) (K ×ˢ P) :=
    hc.comp continuous_snd.continuousOn (fun _ h => hsub h.2)
  exact A.inference w ρ hB hu hK hk hP hsub (h₁.sub h₂).abs
    (fun q hq p hp hx ht => by simp [hz q hq p hp hx ht]) (fun p _ => by simp)

#print axioms inference
#print axioms ordered
#print axioms reports
end Apparatus

end ADM.Quantum.Osgood.Pair.Survey
