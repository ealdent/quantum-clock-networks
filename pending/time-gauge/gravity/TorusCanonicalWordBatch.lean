import TorusCanonicalWordBoxes
import TorusCanonicalWordLate
/-! # All bounded-length words with arbitrary sources in a common Fourier box -/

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


def Fits (m : ℕ) (C L : ℝ) (b : Trial) : Prop :=
  (∀ j, InBox m (source b j)) ∧ scale b C ≤ L

theorem box_reach (hK : IsCompact K) (m k : ℕ) (C L : ℝ) :
    ∃ Y : Set Fock.Space, IsCompact Y ∧ ∀ b, Fits k C L b → ∀ x ∈ K, ∀ l : Word,
      l.length ≤ m → peak l ≤ C → l.play (pair b) x ∈ Y := by
  induction m with
  | zero =>
    refine ⟨K,hK,?_⟩
    intro _ _ x hx l hl _
    cases l with
    | nil => exact hx
    | a _ _ | b _ _ => simp [Word.length] at hl
  | succ m ih =>
    obtain ⟨Y,hY,hy⟩ := ih
    obtain ⟨Z,hZ,hz⟩ := box_image k L hY
    refine ⟨K ∪ Z,hK.union hZ,?_⟩
    intro b hb x hx l hl hp
    rcases extend hl hp with rfl|⟨j,r,v,rfl,hr,hv,hp⟩
    · exact .inl hx
    rw [step_target,ContinuousLinearMap.mul_apply]
    obtain ⟨z,hz'⟩ := hb.1 j
    rw [← ideal_of_array hz']
    exact .inr (hz _ (hy b hb x hx v hv hp) z _ ((scale_bound b j hr).trans hb.2))

theorem Uniform.firing (hU : Uniform P N) (hK : IsCompact K) (m : ℕ) (C L : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b, Fits m C L b → ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K,
      ∀ j : Bool, ∀ r : ℝ, |r| ≤ C →
        ‖command W j r (compareAt P h β t x) -
          compareAt P h β t ((source b j).ideal (strength b j r) x)‖ < ε := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hz : Tendsto (fun h : ℝ => h * L * |M|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds).mul_const
        L).mul_const |M|
  filter_upwards [self_mem_nhdsWithin,hz.eventually (gt_mem_nhds (half_pos he)),
    hU m L K _ hK (half_pos he)]
    with h hh hk hf b hb W β hm t x hx j r hr
  have hp : 0 < h := hh
  have hδ := (scale_bound b j hr).trans hb.2
  have ha := rounding hp W j r (compareAt P h β t x)
  rw [LinearIsometry.norm_map] at ha
  have hbound := ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left hδ hp.le)
    ((hM x hx).trans (le_abs_self M)) (norm_nonneg x)
      (mul_nonneg hp.le ((abs_nonneg _).trans hδ)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hbound.trans_lt hk) (hf β hm t x hx _ (hb.1 j) _ hδ)).trans_eq (add_halves _))

theorem Uniform.paths (hU : Uniform P N) (hK : IsCompact K) (m k : ℕ) (C L : ℝ)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b, Fits k C L b → ∀ W : Built P h (N h) b,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ x ∈ K,
      ∀ l : Word, l.length ≤ m → peak l ≤ C →
        ‖path W l (compareAt P h β t x) - compareAt P h β t (l.play (pair b) x)‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := box_reach hK m k C L
  have hp : 0 < ε / ((m:ℝ)+1) := by positivity
  filter_upwards [hU.firing hY k C L hp] with h hh b hfit W β hm t x hx l hl hb
  apply (telescope W β t (hy b hfit x hx) (hh b hfit W β hm t) hl hb).trans_lt
  exact (mul_lt_mul_of_pos_right ((Nat.cast_le.mpr hl).trans_lt (lt_add_one _)) hp).trans_eq
    (by rw [mul_comm,div_mul_cancel₀ _ (by positivity)])

#print axioms box_reach
#print axioms Uniform.firing
#print axioms Uniform.paths

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
