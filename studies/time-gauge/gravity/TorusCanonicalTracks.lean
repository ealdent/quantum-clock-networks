import TorusCanonicalDiagonal

/-! # A single scale for moving encodings, with a selectable vanishing budget. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TwoPoint (between)
variable {s c a : ℝ} {u : Atlas s c}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (A : Finset Site) (β : ScaleTT.Frame) (r t : Reading a)

variable {X : Type} [MetricSpace X] (L : ℕ → Finset Site) (J : ℕ → X → ↥neutral)

/-- The preparation may depend on the finite apparatus. -/
structure Tracks (N : ℝ → ℕ) : Prop where
  grows : Tendsto N (𝓝[>] (0:ℝ)) atTop
  close : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t : Reading a, ∀ x ∈ K,
        mismatch ρ w (L (N h)) (atPlanck β h) r t (J (N h) x) < ε

/-- The same schedule can make h times any prescribed finite per-level
budget tend to zero. No rate of exhaustion is asserted. -/
theorem tracks_exists [SecondCountableTopology X] [Nonempty X] (hi : ∀ n, Isometry (J n))
    (cost : ℕ → ℝ) : ∃ N, Tracks ρ w L J N ∧
      Tendsto (fun h => h * cost (N h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let I := {β : ScaleTT.Frame // Pair.Matched s β} × Reading a × Reading a
  let E := fun n h (i : I) (x : X) =>
    max (mismatch ρ w (L n) (atPlanck i.1.val h) i.2.1 i.2.2 (J n x)) |h*cost n|
  have hE : ∀ n x, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, E n h i x < ε := by

    intro n x ε he
    have ht : Tendsto (fun h => |h*cost n|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hn : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [zero_mul,abs_zero] using (hn.mul_const (cost n)).abs
    filter_upwards [mismatch_small ρ w (L n) (J n x) he,
      ht.eventually (gt_mem_nhds he)] with h hh hb i
    exact max_lt (hh _ i.1.property _ _) hb
  have hl : ∀ n h i x y, E n h i x ≤ E n h i y + 2*dist x y := by
    intro n h i x y
    unfold E
    refine max_le ?_ ((le_max_right ..).trans (le_add_of_nonneg_right (by positivity)))
    refine (mismatch_lip ρ w (L n) _ _ _ _ (J n y)).trans ?_
    rw [(hi n).dist_eq]
    exact add_le_add (le_max_left ..) le_rfl
  obtain ⟨N,hN,he⟩ := chooseScale E hl hE
  refine ⟨N,⟨hN,?_⟩,?_⟩
  · intro K hK ε hε
    filter_upwards [he K hK ε hε] with h hh β hm r t x hx
    exact (max_lt_iff.mp (hh (⟨β,hm⟩,r,t) x hx)).1

  obtain ⟨x⟩ := ‹Nonempty X›
  let i : I := (⟨Pair.frame s,fun _ => rfl⟩,Sequence.origin w,Sequence.origin w)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he {x} isCompact_singleton ε hε] with h hh
  rw [Real.dist_eq,sub_zero]
  exact (max_lt_iff.mp (hh i x rfl)).2

#print axioms tracks_exists

end ADM.Quantum.Osgood.Quadratic.Canonical
