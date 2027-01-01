import TorusCanonicalWordPulse
/-! # Only linear error accumulation on either coherent path -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


variable {Y : Set Fock.Space}

/-- The command error is only needed on the ideal intermediate vectors. -/
theorem telescope (W : Built P h n b) (β : ScaleTT.Frame) (t : Reading a)
    {x : Fock.Space} (hr : ∀ v : Word, v.length ≤ m → peak v ≤ C → v.play (pair b) x ∈ Y)
    (ha : ∀ y ∈ Y, ∀ j : Bool, ∀ r : ℝ, |r| ≤ C →
      ‖command W j r (compareAt P h β t y) -
        compareAt P h β t ((source b j).ideal (strength b j r) y)‖ < ε)
    (hl : l.length ≤ m) (hp : peak l ≤ C) :
    ‖path W l (compareAt P h β t x) - compareAt P h β t (l.play (pair b) x)‖ ≤
      l.length * ε := by
  induction m generalizing l with
  | zero =>
    cases l with
    | nil => simp [path,Word.play,Word.length]
    | a _ _ | b _ _ => simp [Word.length] at hl
  | succ m ih =>
    rcases extend hl hp with rfl|⟨j,r,v,rfl,hd,hv,hp⟩
    · simp [path,Word.play,Word.length]
    have hg := ih (fun q hq => hr q (Nat.le_succ_of_le hq)) hv hp
    have hs := ha _ (hr v (Nat.le_succ_of_le hv) hp) j r hd
    have he : (step j r v).length = v.length + 1 := by cases j <;> rfl
    rw [step_path,step_target,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,he,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (command W j r (compareAt P h β t (v.play (pair b) x))) _).trans ?_
    rw [← map_sub,Causal.apply_norm (command_unitary W j r)]
    exact add_le_add hg hs.le

/-- One calibration works simultaneously for all words up to the chosen
length and control bound. Inputs are arbitrary on any fixed compact. -/
theorem paths (hc : Calibrated P N b) (hK : IsCompact K) (m : ℕ) (C : ℝ)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K,
      ∀ l : Word, l.length ≤ m → peak l ≤ C →
        ‖path W l (compareAt P h β t x) - compareAt P h β t (l.play (pair b) x)‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := reachable b hK m C
  have hp : 0 < ε / ((m:ℝ)+1) := by positivity
  filter_upwards [firing hc hY C hp] with h hh W β hm t x hx l hl hb
  apply (telescope W β t (hy x hx) (hh W β hm t) hl hb).trans_lt
  exact (mul_lt_mul_of_pos_right ((Nat.cast_le.mpr hl).trans_lt (lt_add_one _)) hp).trans_eq
    (by rw [mul_comm,div_mul_cancel₀ _ (by positivity)])

#print axioms telescope
#print axioms paths

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
