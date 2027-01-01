import TorusQuadraticControlLimit

/-! # Controlled probes under the actual nonlinear clock -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Control
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral)
open Pair.Sample (signal)
open Sequence (origin)
open Bernstein (blend instBlend node cost)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n m : ℕ}


variable {ι : Type} [TopologicalSpace ι] {G : ι → Reading a → instruments}
  {F : Reading a → instruments}
variable (ρ : TorusQuantum.Width) (w : Window u a)

theorem detector_continuous
    (hc : ∀ x : ↥neutral, Continuous (fun z : ι × Reading a => (G z.1 z.2).val x))
    (n m : ℕ) (x : ↥neutral) :
    Continuous (fun i => (detector w (G i) n m).val x) := by
  simp only [detector_val,Bernstein.blend,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply]
  apply continuous_finset_sum
  intro k _
  exact (Bernstein.W (Pointer.read m).val n k).continuous.comp
    ((hc x).comp (continuous_id.prodMk (continuous_const (y:=decoder w (node n k)))))

variable [CompactSpace ι]

theorem family_actual (hp : ∀ i t, Supported A (G i t).val)
    (hb : ∀ i t, ‖(G i t).val‖ ≤ 1)
    (hc : ∀ x : ↥neutral, Continuous (fun z : ι × Reading a => (G z.1 z.2).val x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ i, ∀ x ∈ K, ∀ t : Reading a,
      ‖pull (clockU (atPlanck β h) ρ w) (detector w (G i) n m).val t t x -
        (dynamics w (origin w) t (G i t)).val x‖ < ε := by
  filter_upwards [family_limit w hp hb hc hK (half_pos he)] with n hn
  filter_upwards [hn,Pointer.far A] with m hm hsep
  have hs (i : ι) := detector_support w (hp i) n m
  have hbound (i : ι) := detector_norm w (hp i) (hb i) hsep.1 n
  filter_upwards [Sequence.family_limit ρ w (P:=fun i => (detector w (G i) n m).val)
    hs hbound (detector_continuous w hc n m) hK (half_pos he)] with h hh β hβ i x hx t
  have h₁ := hh β hβ x hx t.val t.property i
  have h₂ := hm i x hx t
  rw [dynamics_apply w (origin w) t _ (hs i)] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves _))

/-- One path, fixed stationary detector. The limiting target uses the
automorphism of the physical algebra at the unknown reading. -/
theorem actual (hp : ∀ t, Supported A (F t).val) (hb : ∀ t, ‖(F t).val‖ ≤ 1)
    (hc : ∀ x : ↥neutral, Continuous (fun t => (F t).val x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ t : Reading a,
      ‖pull (clockU (atPlanck β h) ρ w) (detector w F n m).val t t x -
        (dynamics w (origin w) t (F t)).val x‖ < ε := by
  filter_upwards [family_actual ρ w (G:=fun _ : Unit => F) (fun _ => hp) (fun _ => hb)
      (fun x => (hc x).comp continuous_snd) hK he] with n hn
  filter_upwards [hn] with m hm
  filter_upwards [hm] with h hh β hβ
  exact hh β hβ ()

#print axioms detector_continuous
#print axioms family_actual
#print axioms actual
end ADM.Quantum.Osgood.Quadratic.Control
