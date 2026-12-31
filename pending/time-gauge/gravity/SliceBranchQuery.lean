import SliceBranchObservable

/-! # The branch and clock law on every representative of the constrained state -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
open Sample.Binary (weights site)
variable {h : ℝ} {n : ℕ} (b : Gauge u) (ρ : TorusQuantum.Width)
open Dressed
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.TorusUnitary (Path)
open Multi (vacuum chart)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable (β : ScaleTT.Frame) (w : Window u a) (S : Finset X) (x : X)
open Quantum.Osgood (clockU atPlanck)
open Multi.Transport (rotate)
/-- A query at t, encoded on the initial fiber. It can be evaluated on
any representative. This is a family of relational observables indexed by t. -/
def query (p₁ p₂ : ℝ) (j : Fin 5) (h t : ℝ) (n : ℕ) : Bool × Fin (n+1) → End :=
  Pinch.recorded (Sharp.projection a ρ j p₁ p₂ h) (clockU (atPlanck β h) ρ w t)
    (meter a ρ j p₁ p₂ h) n

theorem query_valid (h t : ℝ) (n : ℕ) :
    let E := query ρ β w p₁ p₂ j h t n
    let P := Sharp.projection a ρ j p₁ p₂ h
    let U := clockU (atPlanck β h) ρ w t
    (∃ D : Resolve.Detector (Bool × Fin (n+1)) Sample.Hilbert, D.effect = E) ∧
    (∀ k, compatible q₁ q₂ b ρ β w x h (E k)) ∧
    (∀ i, ∑ r : Bool, E (r,i) = pinched P U (meter a ρ j p₁ p₂ h) n i) ∧
    (∀ r : Bool, ∑ i, E (r,i) = if r then P else 1-P) := by
  obtain ⟨D,he,hc,hm,hs⟩ := Pinch.recorded_detector (Sharp.is_projection a ρ j p₁ p₂ h)
    (clockU (atPlanck β h) ρ w t) (hermitian a ρ j p₁ p₂ h) (contraction _ _ _ _ _ _) n
  rw [he] at hc hm hs
  exact ⟨⟨D,he⟩,fun k => of_commute _ _ _ _ _ _ _ (hc k),hm,hs⟩

theorem probabilities (hr : Reads q₁ q₂ D) (hs : Split q₁ q₂ D) (hd : 0 ≤ D)
    (hD : D ≤ min T₁ T₂) (hb : WaveBounds u a) (ψ χ : ℝ → ↥neutral)
    (hψ : Localized (label β ρ γ₁ 0) ψ) (hχ : Localized (label β ρ γ₂ 0) χ)
    (n : ℝ → ℕ) (hn : Tendsto n (𝓝[>] 0) atTop) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z v : ℂ, ‖z‖^2 + ‖v‖^2 = 1 →
    let u₀ := prepare ψ χ z v h
    let C := sections q₁ q₂ b ρ β w S x h
    ‖u₀‖ = 1 ∧ (∃ Ψ : ↥C, valid q₁ q₂ b ρ β w S x Ψ ∧ Ψ.val (horizontal 0) = u₀) ∧
    ∀ Ψ : ↥C, valid q₁ q₂ b ρ β w S x Ψ → Ψ.val (horizontal 0) = u₀ →
    ∀ t : ℝ, |t| ≤ D →
    let K := meter a ρ j p₁ p₂ h
    let y := Ψ.val (horizontal t)
    Resolved K (n h) (packetState β ρ w ψ h t) (packetState β ρ w χ h t)
      y z v (accurate q₁ q₂ true t η (n h)) (accurate q₁ q₂ false t η (n h)) δ ∧
    ∀ R, Connected (chart (vacuum q₁ q₂ b) false) S (horizontal 0) R →
    let p := fun k => observed q₁ q₂ b ρ β w S x h (query ρ β w p₁ p₂ j h t (n h) k) Ψ R
    (∑ k, |Pinch.inferred K (n h) y k - p k| < δ) ∧
    ∑ k : Bool × Fin (n h+1), (if first (Sample.raw (n h) k.2) = k.1 then 0 else p k) < δ := by
  have ha := synchronous q₁ q₂ (hr w hb β ρ ψ χ hψ hχ n hn) hd hη hδ
  have hc := Pinch.synchronous_recorded hr hs hd w hb β ρ ψ χ hψ hχ n hn δ hδ
  filter_upwards [self_mem_nhdsWithin,ha,hc] with h hh hi he z v hm
  obtain ⟨hex,hu⟩ := propagate_all q₁ q₂ b ρ β w S x hh (prepare ψ χ z v)
  refine ⟨(hi z v hm).1,hex,?_⟩
  intro Ψ hv hp t ht
  dsimp only
  rw [hu Ψ hv hp t (ht.trans hD)]
  refine ⟨(hi z v hm).2 t ht,?_⟩
  intro R hR
  have ho (L : End) := observed_eq q₁ q₂ b ρ β w S x hh L (Ψ:=Ψ) hv hR
  simp only [ho,hp]
  exact he z v hm t ht
#print axioms query_valid
#print axioms probabilities

end Branch

end ADM.Slice
