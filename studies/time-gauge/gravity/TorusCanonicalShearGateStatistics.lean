import TorusCanonicalShearGateContrast

/-! # A joint quantitative statement for the two port contrasts -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}


/-- Operational contrasts. The first statistic has no echo. -/
def distinguish (i k : Site) (F : Gate ↥neutral) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h ν : ℝ) :=
  ev (F vacuum) (effect k (coupler a ρ j h ν) 1) -
    ev (F (S i vacuum)) (effect k (coupler a ρ j h ν) 1)

def interference (i k : Site) (F : Gate ↥neutral) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h ν : ℝ) :=
  visibility i F (pulseAt k a ρ j h ν) (plus i) -
    visibility i F (pulseAt k a ρ j h ν) (minus i)


variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (i : Site)


private theorem split_bound {x y z w δ : ℝ} (h : |x-z| < δ/2) (g : |y-w| < δ/2) :
    |(x-y)-(z-w)| < δ := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add h g).trans_eq (add_halves δ))

include q₁ q₂ hb in
theorem contrasts {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ min T₁ T₂ →
      ∀ ν : ℝ, |ν| ≤ K → ∀ k : Site,
      let F := run w β ρ j i p₁ p₂ h t
      let d := Readout.pointer u a γ₁ j t
      let e := Readout.pointer u a γ₂ j t
      |distinguish i k F a ρ j h ν - (click ν d - click ν e)| < δ ∧
      |interference i k F a ρ j h ν - Real.cos (ν*(d-e))| < δ := by
  filter_upwards [signal q₁ q₂ w hb β ρ i hK (half_pos hδ),
    coherent q₁ q₂ w hb β ρ i hK (half_pos hδ)] with h hg hf t ht ν hν k
  dsimp only
  constructor
  · have hx := hg t ht ν hν 1 0 (by norm_num) k
    have hy := hg t ht ν hν 0 1 (by norm_num) k
    simp only [input,one_smul,zero_smul,add_zero,zero_add,norm_one,norm_zero,one_pow,
      zero_pow (by decide : 2 ≠ 0),zero_mul,one_mul] at hx hy
    exact split_bound hx hy
  · rw [← retention_gap]
    exact split_bound (hf t ht ν hν _ _ half_plus k) (hf t ht ν hν _ _ half_minus k)

include q₁ q₂ hb in
theorem geometric {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ min T₁ T₂ →
      ∀ ν : ℝ, |ν| ≤ K → ∀ k : Site, ∀ b₁ b₂ : TorusAtlas.Gauge u,
      ∀ x y : ADM.Slice.X,
      let F := run w β ρ j i p₁ p₂ h t
      let d := ADM.Slice.Branch.Tensor.ratio a j ((ADM.Slice.Multi.vacuum q₁ q₂ b₁ false).g (t,x))
      let e := ADM.Slice.Branch.Tensor.ratio a j ((ADM.Slice.Multi.vacuum q₁ q₂ b₂ true).g (t,y))
      |distinguish i k F a ρ j h ν - (click ν d - click ν e)| < δ ∧
      |interference i k F a ρ j h ν - Real.cos (ν*(d-e))| < δ := by
  filter_upwards [contrasts q₁ q₂ w hb β ρ i hK hδ] with h hh t ht ν hν k b₁ b₂ x y
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  simp only [ADM.Slice.Multi.vacuum,
    ADM.Slice.Branch.Tensor.ratio_eq q₁ b₁ x h₁,ADM.Slice.Branch.Tensor.ratio_eq q₂ b₂ y h₂]
  exact hh t ht ν hν k

#print axioms contrasts
#print axioms geometric
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
