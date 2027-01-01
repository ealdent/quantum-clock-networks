import TorusCanonicalWordCircuit
import TorusCanonicalWordPaths
/-! # Interference after actual nonlinear propagation -/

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


theorem half_mix {A B A' B' : ↥neutral} (δ : Bool) (α : ℝ)
    (ha : ‖A - A'‖ < ε) (hb : ‖B - B'‖ < ε) :
    ‖(1/2:ℂ) • (A + bias δ • circle α • B) -
     (1/2:ℂ) • (A' + bias δ • circle α • B')‖ < ε := by
  have hd : ‖bias δ‖ = 1 := by cases δ <;> simp [bias]
  rw [← smul_sub,show A + bias δ • circle α • B - (A' + bias δ • circle α • B') =
    (A-A') + bias δ • circle α • (B-B') by simp only [smul_sub]; abel,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans_lt ?_
  rw [norm_smul,hd,norm_smul,circle_norm,one_mul,one_mul]
  linarith only [ha,hb]

/-- Vector comparison for each port, with arbitrary phase and paths.
    The clock study time is internal to the evolved input alone. -/
theorem amplitudes (hc : Calibrated P N b) (hK : IsCompact K)
    (m : ℕ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K,
      ∀ l v : Word, l.length ≤ m → v.length ≤ m → peak l ≤ C → peak v ≤ C →
      ∀ α : ℝ, ∀ δ : Bool,
        ‖port W l v α δ (P.launched h β t x) -
          compareAt P h β t (output (pair b) l v α δ (Fock.flow (elapsed s c t) x))‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := sweep s c a hK
  filter_upwards [paths hc hY m C he] with h hh W β hm t x hx l v hl hv hp hq α δ
  have hs := hh W β hm t _ (hy x hx t).1
  rw [← compare_input,port,output,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,← Complex.coe_smul (1/2:ℝ),
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_smul,map_add]
  exact half_mix δ α (hs l hl hp) (hs v hv hq)

/-- Perturbed launch, e.g. the finite neutral list of `Surface.book`. -/
theorem robust (hc : Calibrated P N b) (hK : IsCompact K)
    (m : ℕ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K,
      ∀ y : ↥neutral, ‖y - P.initial h x‖ ≤ h →
      ∀ l v : Word, l.length ≤ m → v.length ≤ m → peak l ≤ C → peak v ≤ C →
      ∀ α : ℝ, ∀ δ : Bool,
        ‖port W l v α δ (arrived ρ w h β t y) -
          compareAt P h β t (output (pair b) l v α δ (Fock.flow (elapsed s c t) x))‖ < ε := by
  filter_upwards [amplitudes hc hK m C (half_pos he),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos he))]
    with h hh hδ W β hm t x hx y hy l v hl hv hp hq α δ
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (port W l v α δ (P.launched h β t x)) _).trans_lt ?_
  rw [← map_sub]
  have hs := port_norm W l v α δ (arrived ρ w h β t y - P.launched h β t x)
  rw [arrived_dist] at hs
  exact (add_lt_add ((hs.trans hy).trans_lt hδ) (hh W β hm t x hx l v hl hv hp hq α δ)).trans_eq
    (add_halves _)

#print axioms half_mix
#print axioms amplitudes
#print axioms robust

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
