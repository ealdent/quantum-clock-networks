import TorusCanonicalSurfaceFrame

/-! # Duhamel comparison for graph pulses, before forming either port -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

variable (P : Apparatus ρ w D)

def gap (q : Source) (n : ℕ) (h : ℝ) (β : ScaleTT.Frame)
    (t : Reading a) (l : ℝ) (x : Fock.Space) : ℝ :=
  ‖(fire P q n h l).val (compareAt P h β t x) -
    compareAt P h β t (kick l (q.field n) x)‖

theorem gap_lip (q : Source) (n : ℕ) (h : ℝ) (β : ScaleTT.Frame)
    (t : Reading a) (l : ℝ) (x y : Fock.Space) :
    gap P q n h β t l x ≤ gap P q n h β t l y + 2 * dist x y := by
  let A := (compareAt P h β t).toContinuousLinearMap
  exact Kick.gap_lip (P := (fire P q n h l).val ∘L A)
    (Q := A ∘L kick l (q.field n))
    (fun z => (fire_norm P q n h l _).trans ((compareAt P h β t).norm_map z))
    (fun z => ((compareAt P h β t).norm_map _).trans (kick_norm l (q.field_sa n) z)) x y

/-- Uniformity in the pulse strength follows from the compact orbit of the
bounded generator, not a claim of operator norm convergence. -/
theorem gap_limit (q : Source) (n : ℕ) (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ l : ℝ, |l| ≤ C → gap P q n h β t l x < ε := by
  have hk : Continuous (fun l => kick l (q.field n)) :=
    continuous_iff_continuousAt.mpr fun l =>
      (ADM.Slice.GroupLaw.phase_deriv (q.field n) l).continuousAt
  have hY := ((isCompact_Icc (a:= -C) (b:=C)).prod hK).image
    ((hk.comp continuous_fst).clm_apply continuous_snd)
  let η := ε/(|C|+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [generator_limit P q n hY hη] with h hh β hm t x hx l hl
  refine (Kick.bound (q.field n) (generator_sa P q n h)
    (compareAt P h β t) x hl (ε:=η) ?_).trans_lt ?_
  · exact fun r hr => (hh β hm t _ ⟨(r,x),⟨abs_le.mp hr,hx⟩,rfl⟩).le
  exact (mul_lt_mul_of_pos_left ((hl.trans (le_abs_self C)).trans_lt (lt_add_one _)) hη).trans_eq
    (div_mul_cancel₀ ε (by positivity : |C| + 1 ≠ 0))

def pulseGap (q : Source) (n : ℕ) (h : ℝ) (β : ScaleTT.Frame)
    (t : Reading a) (l : ℝ) (x : Fock.Space) : ℝ :=
  ‖(fire P q n h l).val (compareAt P h β t x) -
    compareAt P h β t (q.ideal l x)‖

theorem pulse_bound (q : Source) (n : ℕ) (h : ℝ) (β : ScaleTT.Frame)
    (t : Reading a) (l : ℝ) (x : Fock.Space) :
    pulseGap P q n h β t l x ≤
      gap P q n h β t l x + ‖kick l (q.field n) x - q.ideal l x‖ := by
  unfold pulseGap gap
  refine (norm_sub_le_norm_sub_add_norm_sub _ (compareAt P h β t (kick l (q.field n) x)) _).trans_eq ?_
  rw [← map_sub,LinearIsometry.norm_map]

theorem pulse_limit (q : Source) (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ l : ℝ, |l| ≤ C → pulseGap P q n h β t l x < ε := by
  filter_upwards [q.cutoff C hK (half_pos he)] with n hn
  filter_upwards [gap_limit P q n C hK (half_pos he)] with h hh β hm t x hx l hl
  exact (pulse_bound P q n h β t l x).trans_lt
    ((add_lt_add (hh β hm t x hx l hl) (hn x hx l hl)).trans_eq (add_halves _))

#print axioms gap_lip
#print axioms gap_limit
#print axioms pulse_limit
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
