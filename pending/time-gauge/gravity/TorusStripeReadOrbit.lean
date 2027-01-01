import TorusStripeReadQuantum
import TorusOrbitFlowReplace

/-! # Smooth cylinder tests that are exactly invariant under residual translations -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

namespace Control

def submean (j : I) (g : (Mode S → ℂ) → ℝ) (z : Mode S → ℂ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ t in (0:ℝ)..2*Real.pi,
    g (turn (AntiWick.Infinite.component j ∘ embed S) t z)

theorem submean_smooth (j : I) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (submean j g) := by
  have he : ContDiff ℝ 2 (fun q : (Mode S → ℂ) × ℝ =>
      turn (AntiWick.Infinite.component j ∘ embed S) q.2 q.1) := by
    apply contDiff_pi.mpr
    intro i
    simp only [turn,Bargmann.phase]
    have hx : ContDiff ℝ 2 (fun q : (Mode S → ℂ) × ℝ =>
        ((q.2 * (AntiWick.Infinite.component j ∘ embed S) i : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul contDiff_const)
    exact ((hx.mul contDiff_const).cexp).mul ((contDiff_apply ℝ ℂ i).comp contDiff_fst)
  refine contDiff_iff_contDiffAt.mpr fun z => ContDiffAt.mul contDiffAt_const ?_
  exact integral_smooth (n:=2) (f:=g ∘ fun q : (Mode S → ℂ) × ℝ =>
    turn (AntiWick.Infinite.component j ∘ embed S) q.2 q.1)
      Real.two_pi_pos.le (fun _ _ => (hg.comp he).contDiffAt)

theorem orbit_profile (hg : ContDiff ℝ 2 g)
    (he : ∀ z, f z = g (saturate r (z ∘ embed S))) :
    ∃ q : (Mode S → ℂ) → ℝ, ContDiff ℝ 2 q ∧
      ∀ z, Packet.orbit f z = q (saturate r (z ∘ embed S)) := by
  have one (j : I) {F : Labels → ℝ} {G : (Mode S → ℂ) → ℝ}
      (h : ∀ z, F z = G (saturate r (z ∘ embed S))) (z : Labels) :
      Packet.circle j F z = submean j G (saturate r (z ∘ embed S)) := by
    have hfun (t : ℝ) :
        F (turn (AntiWick.Infinite.component j) t z) =
        G (turn (AntiWick.Infinite.component j ∘ embed S) t (saturate r (z ∘ embed S))) := by
      rw [h,← saturate_turn]; rfl
    simp only [Packet.circle,submean,hfun]
  exact ⟨submean 0 (submean 1 (submean 2 g)),
    submean_smooth 0 (submean_smooth 1 (submean_smooth 2 hg)),
    one 0 (one 1 (one 2 he))⟩

private theorem circle_pos (j : I) (hc : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hp : 0 < f α) : (∀ z, 0 ≤ Packet.circle j f z) ∧ 0 < Packet.circle j f α := by
  have h : 0 < 2*Real.pi := Real.two_pi_pos
  constructor
  · exact fun z => mul_nonneg (inv_pos.mpr h).le
      (intervalIntegral.integral_nonneg h.le (fun _ _ => hn _))
  · apply mul_pos (inv_pos.mpr h)
    apply intervalIntegral.integral_pos h
    · have hh := hc.comp ((Packet.turn_continuous j).comp
        (show Continuous (fun t : ℝ => (α,t)) by fun_prop))
      exact hh.continuousOn
    · exact fun _ _ => hn _
    · refine ⟨0,Set.left_mem_Icc.mpr h.le,?_⟩
      have hz : turn (AntiWick.Infinite.component j) 0 α = α := by
        funext i; simp [turn,Bargmann.phase]
      simpa only [hz] using hp

theorem orbit_positive (hc : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hp : 0 < f α) : 0 < Packet.orbit f α := by
  have h₂ := circle_pos 2 hc hn hp
  have c₂ := Packet.circle_continuous 2 hc
  have h₁ := circle_pos 1 c₂ h₂.1 h₂.2
  exact (circle_pos 0 (Packet.circle_continuous 1 c₂) h₁.1 h₁.2).2

theorem orbit_outside {A : Labels → Prop}
    (ha : ∀ j t z, A z → A (turn (AntiWick.Infinite.component j) t z))
    (hf : ∀ z, A z → f z = 0) : ∀ z, A z → Packet.orbit f z = 0 := by
  have one (j : I) (u : Labels → ℝ) (hu : ∀ z, A z → u z = 0) :
      ∀ z, A z → Packet.circle j u z = 0 := by
    intro z hz
    have he : (fun t => u (turn (AntiWick.Infinite.component j) t z)) = fun _ => 0 :=
      funext fun t => hu _ (ha j t z hz)
    rw [Packet.circle,he]; simp
  exact one 0 _ (one 1 _ (one 2 _ hf))

end Control

#print axioms Control.orbit_profile
#print axioms Control.orbit_positive
#print axioms Control.orbit_outside

end ADM.Quantum.TorusAtlas.Stripe
