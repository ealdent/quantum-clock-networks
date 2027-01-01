import TorusCanonicalWordBatch
/-! # Coherent comparison with changing graph hypotheses -/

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


theorem Uniform.amplitudes (hU : Uniform P N) (hK : IsCompact K)
    (m k : ℕ) (C L : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b, Fits k C L b → ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K,
      ∀ l v : Word, l.length ≤ m → v.length ≤ m → peak l ≤ C → peak v ≤ C →
      ∀ α : ℝ, ∀ δ : Bool,
        ‖port W l v α δ (P.launched h β t x) -
          compareAt P h β t (output (pair b) l v α δ (Fock.flow (elapsed s c t) x))‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := sweep s c a hK
  filter_upwards [hU.paths hY m k C L he] with h hh b hfit W β hm t x hx l v hl hv hp hq α δ
  have hs := hh b hfit W β hm t _ (hy x hx t).1
  rw [← compare_input,port,output,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,← Complex.coe_smul (1/2:ℝ),
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_smul,map_add]
  exact half_mix δ α (hs l hl hp) (hs v hv hq)

/-- Perturbed launch, e.g. the finite neutral list of `Surface.book`. -/
theorem Uniform.robust (hU : Uniform P N) (hK : IsCompact K)
    (m k : ℕ) (C L : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b, Fits k C L b → ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K,
      ∀ y : ↥neutral, ‖y - P.initial h x‖ ≤ h →
      ∀ l v : Word, l.length ≤ m → v.length ≤ m → peak l ≤ C → peak v ≤ C →
      ∀ α : ℝ, ∀ δ : Bool,
        ‖port W l v α δ (arrived ρ w h β t y) -
          compareAt P h β t (output (pair b) l v α δ (Fock.flow (elapsed s c t) x))‖ < ε := by
  filter_upwards [hU.amplitudes hK m k C L (half_pos he),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos he))]
    with h hh hδ b hfit W β hm t x hx y hy l v hl hv hp hq α δ
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (port W l v α δ (P.launched h β t x)) _).trans_lt ?_
  rw [← map_sub]
  have hs := port_norm W l v α δ (arrived ρ w h β t y - P.launched h β t x)
  rw [arrived_dist] at hs
  exact (add_lt_add ((hs.trans hy).trans_lt hδ) (hh b hfit W β hm t x hx l v hl hv hp hq α δ)).trans_eq
    (add_halves _)

theorem Uniform.joint (hU : Uniform P N) (hK : IsCompact K)
    (m k : ℕ) (C L : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b, Fits k C L b → ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K, ‖x‖ = 1 →
      ∀ y : ↥neutral, ‖y‖ = 1 → ‖y - P.initial h x‖ ≤ h →
      ∀ l v : Word, l.length ≤ m → v.length ≤ m → peak l ≤ C → peak v ≤ C →
      ∀ α : ℝ, Agrees W l v α β t x y ε := by
  filter_upwards [hU.robust hK m k C L (half_pos he)]
    with h hh b hfit W β hm t x hx h₁ y h₂ hy l v hl hv hp hq α
  have hs := hh b hfit W β hm t x hx y hy l v hl hv hp hq α
  constructor
  · rw [circuit_eq]
    exact join_error (hs true) (hs false)
  intro i
  have ha := born_error ((port_norm W l v α (i == 0) _).trans_eq
    (arrived_unit ρ w h β t h₂))
    (((compareAt P h β t).norm_map _).le.trans
     ((result_le b l v α (i == 0) s c t x).trans_eq h₁)) (hs _)
  rw [LinearIsometry.norm_map] at ha
  rw [born]
  exact ha

#print axioms Uniform.amplitudes
#print axioms Uniform.robust
#print axioms Uniform.joint

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
