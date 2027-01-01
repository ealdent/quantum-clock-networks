import TorusSharpFiniteReports
import TorusSharpFinite

/-! # Uniform control is equivalent to success on every refinement -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

/-- Family of finite polynomial readings with a freely selected cutoff. -/
abbrev Decoder := ∀ h : ℝ, 0 < h → ℕ → ↥neutral →L[ℂ] ↥neutral

variable {S : Decoder} {X Y : State} {f k : ℝ → ℝ} {m : ℝ → ℕ}

/-- Every preassigned refinement, without an upper bound on its growth. -/
def Every (T : ℝ) (S : Decoder) (m : ℝ → ℕ) (X : State) (f : ℝ → ℝ) :=
  ∀ n : ℝ → ℕ, (∀ h > 0, m h ≤ n h) → Reports T (fun h hh => S h hh (n h)) X f

theorem every_iff :
    Every T S m X f ↔
      ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ n ≥ m h, ∀ t, |t| ≤ T →
        ‖S h hh n (X h t) - (f t:ℂ) • X h t‖ < ε := by
  refine ⟨?_,fun he n hn δ hd => ?_⟩
  · intro he δ hd
    classical
    let A := fun (h : ℝ) (n : ℕ) =>
      ∀ hh : 0 < h, ∀ t, |t| ≤ T → ‖S h hh n (X h t) - (f t:ℂ) • X h t‖ < δ
    have aux (h : ℝ) : ∃ n, m h ≤ n ∧ (A h n → ∀ j ≥ m h, A h j) := by
      by_cases ha : ∀ j ≥ m h, A h j
      · exact ⟨m h,le_rfl,fun _ => ha⟩
      push_neg at ha
      obtain ⟨j,hj,hb⟩ := ha
      exact ⟨j,hj,fun hj' => (hb hj').elim⟩
    choose n hn ha using aux
    filter_upwards [he n (fun h _ => hn h) δ hd] with h hh
    intro hp j hj
    exact ha h hh j hj hp
  · filter_upwards [he δ hd] with h hh
    exact fun hp => hh hp _ (hn h hp)

theorem every_of_finite (hs : Concentrates T f X Y)
    (hx : ∀ h > 0, ∀ t, ‖X h t‖ = 1)
    (hk : Tendsto k (𝓝[>] 0) (𝓝 0)) (hp : ∀ h > 0, 0 < k h)
    (hf : ∀ h, ∀ hh : 0 < h, ∀ t, |t| ≤ T → ∀ n ≥ m h,
      ‖S h hh n (X h t) - (f t:ℂ) • X h t‖^2 ≤
        2*(‖Y h t - (f t:ℂ) • X h t‖^2 + (k h/2)^2 * ‖X h t‖^2)) :
    Every T S m X f := by
  rw [every_iff]
  intro δ hd
  have hd' : 0 < δ/4 := by positivity
  filter_upwards [hs _ hd',hk.eventually (gt_mem_nhds hd')] with h hu hk'
  intro hh n hn t ht
  have hb := hf h hh t ht n hn
  rw [hx h hh t] at hb
  have hu' := lt_of_abs_lt (hu t ht)
  apply lt_of_pow_lt_pow_left₀ 2 hd.le
  nlinarith only [hb,sq_lt_sq' (by linarith [norm_nonneg (Y h t - (f t:ℂ) • X h t)]) hu',
    sq_lt_sq' (by linarith [hp h hh] : -(δ/4) < k h) (show k h < δ/4 from hk'),sq_nonneg δ]

theorem Every.concentrates (he : Every T S m X f)
    (ht : ∀ h, ∀ hh : 0 < h, ∀ t, Tendsto (fun n => S h hh n (X h t)) atTop (𝓝 (Y h t))) :
    Concentrates T f X Y := by
  intro δ hd
  filter_upwards [(every_iff.mp he) _ (half_pos hd),self_mem_nhdsWithin] with h hs hh
  intro t hb
  rw [abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (le_of_tendsto ((ht h hh t).sub_const ((f t:ℂ) • X h t)).norm ?_)
    (half_lt_self hd)
  filter_upwards [eventually_ge_atTop (m h)] with n hn
  exact (hs hh n hn _ hb).le
#print axioms every_iff
#print axioms every_of_finite
#print axioms Every.concentrates

end ADM.Quantum.Sharp.Free
