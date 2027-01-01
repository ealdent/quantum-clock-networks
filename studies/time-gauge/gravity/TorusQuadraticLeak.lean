import TorusQuadraticLeakCost
import TorusOsgoodLeakage

/-! # Leakage relative to the expectation of the same positive quadratic symbol -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord cutoff weakCoord weaken)
open TorusAtlas.Clip (Window domain)
open TorusQuantum (Mode)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode embed)
open AntiWick.Infinite.Packet (Labels)
open Noise
open scoped ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
variable {s c a t J l L : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site}

open MeasureTheory
open AntiWick.Infinite (diagonal diagonal_integrable)

/-- Pointwise control of the finite first cost by the symbol itself gives a form bound
on the full Fock space, without any restriction on spectator occupations. -/
theorem relative_leakage {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {F : Symbol2 ι} {G : Probe κ} (e : ι ↪ κ)
    (hl : ∀ z, G.value z = F.value (z ∘ e)) {C : ℝ}
    (h : ∀ z, firstCost Finset.univ F z ≤ C * F.value z) (x : Fock κ) :
    ‖G.residual x‖^2 ≤ C * expect G.op x := by
  have hm : Spectator e F.op G.op := by
    rw [Probe.same (G:=F.toProbe.extend e) hl]
    exact spectator_extend _ _
  have hp : Spectator e (F.toProbe.product F.toProbe).op (G.product G).op := by
    have hq (z : κ → ℂ) :
        (G.product G).value z = ((F.toProbe.product F.toProbe).extend e).value z :=
      congrArg₂ (· * ·) (hl z) (hl z)
    rw [Probe.same hq]
    exact spectator_extend _ _
  rw [Probe.residual_sq]
  refine hasSum_le (fun r => ?_) ((hp.sub (hm.mul hm)).forms x) ((hm.forms x).mul_left C)
  refine (residual_first F (slice r x)).trans ?_
  change _ ≤ C * expect F.toProbe.op (slice r x)
  rw [meanSq,expect,Probe.op,diagonal,Complex.ofReal_re,← integral_const_mul]
  refine integral_mono (first_sq Finset.univ F (slice r x)).1
    ((diagonal_integrable F.value F.measurable F.bounded (slice r x)).const_mul C) fun z => ?_
  rw [← mul_assoc C]
  exact mul_le_mul_of_nonneg_right (h z) (sq_nonneg _)

/-- The position mass may vanish. The constant does not depend on the Planck scale,
the number of retained modes, or the input vector. -/
theorem leakage (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ (S : Finset Site) (L l t : ℝ), 1 ≤ L → (∀ i ∈ S, siteFreq i ≤ L) →
        0 ≤ l → l ≤ 1 → |t| ≤ a → ∀ G : Probe AllMode,
        (∀ z : Labels, G.value z = quad l (weaken (cutoff S (phasePoint β ρ w t z)))) →
        ∀ x : Fock AllMode, ‖G.residual x‖^2 ≤ C * β.hbar * L * expect G.op x := by
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  refine ⟨4 * leakFactor s a ρ J,mul_pos (by norm_num) (leakFactor_pos _ _ _ _),?_⟩
  intro β hw S L l t hL hs hl hu ht G hg x
  obtain ⟨F,hf⟩ := realize β ρ w S ht (e:=quad l) (fun _ _ => (quad_smooth l).contDiffAt)
  exact relative_leakage (F:=(hf.bdd.dilate β.positive.le).symbol) (embed S)
    (fun z => (hg z).trans (full_value hf z).symm)
    (first_bound hf hj hw hL hs hl hu ht) x

#print axioms relative_leakage
#print axioms leakage
end ADM.Quantum.Osgood.Quadratic
