import OscillatorADMStage

/-! # Uniform first derivative and local generator convergence on arbitrary compact families -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Smoothing
open Set
open Classical


structure GraphNorm (m c : ℝ) (σ₀ : R) (p : P) (F : R → P) (σ r : R) (ε : ℝ) : Prop where
  value : ‖embed (F σ) - embed (onCore m c σ₀ σ p)‖ < ε
  first : ‖derivative F σ r - slope m c σ₀ p σ r‖ < ε
  action : ‖embed (generator m (rate r σ) (F σ)) -
    embed (generator m (rate r σ) (onCore m c σ₀ σ p))‖ < ε

private theorem combine {ε : ℝ} {u v w : Space} (a : ‖u-v‖ < ε/2) (b : ‖v-w‖ < ε/2) :
    ‖u-w‖ < ε :=
  (norm_sub_le_norm_sub_add_norm_sub u v w).trans_lt ((add_lt_add a b).trans_eq (add_halves ε))

variable {S T : Set R}

theorem compact_jet (m c : ℝ) (σ₀ : R) (p : P) (h : CompactSet S) (k : CompactSet T)
    (hp : ∀ σ ∈ S, Profile.Positive σ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ σ ∈ S, ∀ r ∈ T, GraphNorm m c σ₀ p (trial m c σ₀ p n) σ r ε := by
  obtain ⟨K,b⟩ := h.band hp
  obtain ⟨M,_,g⟩ := k.bound
  let X := (↥S) × (↥T)
  let u (x : X) : R := x.1.val
  let l (x : X) : R := x.2.val
  have hu (x : X) : u x ∈ S := x.1.property
  have hl (x : X) : l x ∈ T := x.2.property
  let sample (x : X) : Sample K M := ⟨u x,l x,b _ (hu x),g _ (hl x)⟩
  have a := core_tracks h hu b m c σ₀ p
  have w := (a.apply_generator m (rate_labels h hu b k hl)).smul (-Complex.I/(c:ℂ))
  have z := a.apply_generator m (Labels.same (fun x : X => rate (l x) (u x))
    (b := M / K.lo) (fun x => (sample x).rate_bound))
  have εp : 0 < ε/2 := by positivity
  filter_upwards [enough K (max M (M/K.lo)) _ εp,a.strong _ εp,w.strong _ εp,z.strong _ εp]
    with n hn v d e σ hσ r hr
  let x : X := (⟨σ,hσ⟩,⟨r,hr⟩)
  have bd (y : Point) : eval y ((smoothMap n).map σ) ∈ (band n).interval :=
    hn.2.1 ((smoothMap n).keeps σ (b _ hσ) y)
  have cap (y : Point) : |eval y ((smoothMap n).map r)| ≤ size n := by
    have s := (smoothMap n).keeps r (fun z => abs_le.mp (g r hr z)) y
    exact (abs_le.mpr s).trans ((le_max_left _ _).trans hn.2.2)
  have cap' (y : Point) : |eval y (rate r σ)| ≤ size n :=
    ((sample x).rate_bound y).trans ((le_max_right _ _).trans hn.2.2)
  let y : Sample (band n) (size n) := ⟨_,_,bd,cap⟩
  let y' : Sample (band n) (size n) := ⟨_,_,bd,cap'⟩
  let A := stage m c σ₀ p n
  constructor
  · exact combine ((A.value y).trans_le hn.1) (v x)
  · rw [trial_derivative]
    apply combine ((A.first y).trans_le hn.1)
    simp only [slope]
    simpa only [map_smul] using d x
  · exact combine ((A.action y').trans_le hn.1) (e x)

#print axioms compact_jet
end Smoothing
end ADM.Quantum.HalfFock.Oscillator.Approx
