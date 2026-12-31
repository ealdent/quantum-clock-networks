import SliceBranchLocal

/-! # A perfect phase experiment on solutions with no pointwise commuting extension -/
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
open Coherent (Contrast plus minus select align)
theorem distinguish (hd : Distinct.Separated q₁ q₂) (hs : Split q₁ q₂ D)
    (hD : 0 ≤ D) (hb : WaveBounds u a) (ψ χ : ℝ → ↥neutral)
    (hψ : Localized (label β ρ γ₁ 0) ψ) (hχ : Localized (label β ρ γ₂ 0) χ)
    (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
    let m := align (ψ h) (χ h) • χ h
    let r := plus (ψ h) m
    let l := minus (ψ h) m
    let A := select r
    let V := sections q₁ q₂ b ρ β w S x h
    (∃ Ψ Φ : ↥V, valid q₁ q₂ b ρ β w S x Ψ ∧ valid q₁ q₂ b ρ β w S x Φ ∧
      Ψ.val (horizontal 0) = r ∧ Φ.val (horizontal 0) = l) ∧
    ‖r‖ = 1 ∧ ‖l‖ = 1 ∧ IsStarProjection A ∧
    (∀ Ψ : ↥V, valid q₁ q₂ b ρ β w S x Ψ →
      valid q₁ q₂ b ρ β w S x (action q₁ q₂ b ρ β w S x h A Ψ)) ∧
    born A r = 1 ∧ born A l = 0 ∧ ¬ extendsAt q₁ q₂ b ρ β w x h A ∧
    ∀ (ι : Type) [Fintype ι] (D : Resolve.Detector ι ↥neutral),
      (∀ i, extendsAt q₁ q₂ b ρ β w x h (D.effect i)) →
      ∑ i, |born (D.effect i) r - born (D.effect i) l| < δ := by
  let e := min (1/16) (δ/10)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have hu : e ≤ 1/16 := min_le_left _ _
  have hsmall : 8*e < δ := by
    have h := show e ≤ δ/10 from min_le_right _ _
    linarith only [h,hδ]
  filter_upwards [self_mem_nhdsWithin,Coherent.packets hs hD w hb β ρ ψ χ hψ hχ e he hu]
    with h hh heq
  let m := align (ψ h) (χ h) • χ h
  let r := plus (ψ h) m
  let l := minus (ψ h) m
  obtain ⟨hr,_,_,hl⟩ := heq.2
  obtain ⟨hn,hb'⟩ := blind q₁ q₂ b ρ β w x hd hh hr
  obtain ⟨Ψ,hΨ,h₁⟩ := (propagate_all q₁ q₂ b ρ β w S x hh (fun _ => r)).1
  obtain ⟨Φ,hΦ,h₂⟩ := (propagate_all q₁ q₂ b ρ β w S x hh (fun _ => l)).1
  exact ⟨⟨Ψ,Φ,hΨ,hΦ,h₁,h₂⟩,hr.unit,hr.other,hr.projector,
    fun _ hf => maps q₁ q₂ b ρ β w S x hh (select r) hf,hr.accept,hl,hn,
    fun ι _ M hc => (hb' ι M hc).trans_lt hsmall⟩
#print axioms distinguish

end Branch

end ADM.Slice
