import TorusQuadraticControlActual
import TorusGravitonJointPositive

/-! # Positivity, normalization and direct experimental comparison -/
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

variable (ρ : TorusQuantum.Width) (w : Window u a) {F : Reading a → instruments}

theorem detector_pos (hp : ∀ t, Supported A (F t).val)
    (hs : ∀ t, Pair.Sample.Positive (F t).val) (hm : Disjoint A (Pair.band m)) (n : ℕ) :
    Pair.Sample.Positive (detector w F n m).val := by
  intro x
  rw [detector_val,blend,map_sum]
  apply Finset.sum_nonneg
  intro k _
  have h := Canonical.separate (hp (decoder w (node n k))) (Pointer.supported m).1 hm
  rw [← (Bernstein.W_commute h n k).eq]
  exact Pair.Joint.positive_effect (hs _) (Pointer.read_sa m) (Pointer.norm_read_val m)
    h n k.val x

/-- The same pointer and polynomial degree preserve completeness of every
finite-outcome measurement exactly, even for noncommuting target effects. -/
theorem detector_povm {l : ℕ} {G : Fin l → Reading a → instruments}
    (hp : ∀ i t, Supported A (G i t).val)
    (hs : ∀ t, Pair.Sample.IsPOVM (fun i => (G i t).val))
    (hm : Disjoint A (Pair.band m)) (n : ℕ) :
    Pair.Sample.IsPOVM (fun i => (detector w (G i) n m).val) := by
  refine ⟨fun i => detector_sa w (hp i) (fun t => (hs t).selfadjoint i) hm n,
    fun i => detector_pos w (hp i) (fun t => (hs t).positive i) hm n,?_⟩
  simp only [detector_val,blend]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl ?_).trans (Bernstein.W_sum (Pointer.read m).val n)
  intro k _
  rw [← Finset.mul_sum,(hs (decoder w (node n k))).total,mul_one]

variable {ι : Type} [TopologicalSpace ι] [CompactSpace ι]
  {G : ι → Reading a → instruments}

/-- Direct comparison on the physical output, with no limiting action in
the statement. The time-dependent operation on the right is the benchmark. -/
theorem family_calibrated (hp : ∀ i t, Supported A (G i t).val)
    (hb : ∀ i t, ‖(G i t).val‖ ≤ 1)
    (hc : ∀ x : ↥neutral, Continuous (fun z : ι × Reading a => (G z.1 z.2).val x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ i, ∀ x ∈ K, ∀ t : Reading a,
      let y := clockU (atPlanck β h) ρ w t x
      ‖(detector w (G i) n m).val y - (G i t).val y‖ < ε := by
  letI := Sequence.compact_reading a
  have ht := Sequence.family_limit ρ w (P:=fun z : ι × Reading a => (G z.1 z.2).val)
    (fun z => hp z.1 z.2) (fun z => hb z.1 z.2) hc hK (half_pos he)
  filter_upwards [family_actual ρ w hp hb hc hK (half_pos he)] with n hn
  filter_upwards [hn] with m hm
  filter_upwards [hm,ht] with h hh hq β hβ i x hx t
  have h₁ := hh β hβ i x hx t
  rw [dynamics_apply w (origin w) t _ (hp i t)] at h₁
  have h₂ := hq β hβ x hx t.val t.property (i,t)
  rw [norm_sub_rev] at h₂
  have ho := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves _))
  rw [pull,pull,← map_sub,LinearIsometryEquiv.norm_map] at ho
  exact ho

theorem calibrated (hp : ∀ t, Supported A (F t).val) (hb : ∀ t, ‖(F t).val‖ ≤ 1)
    (hc : ∀ x : ↥neutral, Continuous (fun t => (F t).val x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ t : Reading a,
      let y := clockU (atPlanck β h) ρ w t x
      ‖(detector w F n m).val y - (F t).val y‖ < ε := by
  filter_upwards [family_calibrated ρ w (G:=fun _ : Unit => F) (fun _ => hp) (fun _ => hb)
      (fun x => (hc x).comp continuous_snd) hK he] with n hn
  filter_upwards [hn] with m hm
  filter_upwards [hm] with h hh β hβ
  exact hh β hβ ()

#print axioms detector_pos
#print axioms detector_povm
#print axioms family_calibrated
#print axioms calibrated
end ADM.Quantum.Osgood.Quadratic.Control
