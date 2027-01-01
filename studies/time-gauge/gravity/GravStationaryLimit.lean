import GravStationaryBase
import ChernNormSegment

/-!
# Independent realizations of the gravitational and scalar profiles

A unit-density metric is fixed once for each value of the integrated
Chern–Simons observable. Its scalar can then vary freely. The mean
value theorem along the positive cone removes metric dependence from
smeared interaction integrals using only the scalar chain rule.
-/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open Stationary (Critical)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

open Filter
open scoped Topology

def base (w : ℝ) : Q := (Chern.realize_value 0 w).choose

def fixed (w : ℝ) (h : R) : Q := config (g (base w)).q h (admissible _)

theorem fixed_volume (w : ℝ) (h : R) : (g (fixed w h)).v = 1 :=
  (Chern.realize_value 0 w).choose_spec.1

theorem fixed_theta (w : ℝ) (h : R) : region.calculus.value (fixed w h) Chern.label = w := by
  have hg : (g (fixed w h)).G = (g (base w)).G := rfl
  have e : region.calculus.value (fixed w h) Chern.label =
      region.calculus.value (base w) Chern.label := by rw [Chern.value_label,Chern.value_label,hg]
  have hc : region.calculus.value (Chern.realize_value 0 w).choose Chern.label = w :=
    (Chern.realize_value 0 w).choose_spec.2.2
  rw [e,base,hc]

theorem fixed_scalar (w : ℝ) (h : R) : phi (fixed w h) = h := rfl

theorem same_scalar_integral (u : Interaction) (f : R) {z y : Q} (e : phi z = phi y) :
    avg (f * region.read z u.val) = avg (f * region.read y u.val) := by
  obtain ⟨x,h⟩ := Chern.mean_momentum y z (region.constant f * u.val)
  have he : region.velocity x scalar (z.val-y.val) = 0 := by
    rw [velocity_scalar,map_sub,(project_iff _).mpr (admissible z).1,
      (project_iff _).mpr (admissible y).1]
    exact sub_eq_zero.mpr e
  rw [← region.euler,Region.velocity_mul,Region.velocity_const,u.field,he,mul_zero,
    zero_mul,mul_zero,add_zero,map_zero] at h
  change 0 = avg (region.read z _) - avg (region.read y _) at h
  rw [map_mul (region.read z),map_mul (region.read y),Region.read_const,Region.read_const] at h
  exact sub_eq_zero.mp h.symm

theorem fixed_half (w : ℝ) (h : R) : region.read (fixed w h) halfDensity = 1 := by
  apply eval_ext
  intro x
  rw [read_halfDensity,fixed_volume,map_one,Real.sqrt_one]

theorem same_generator (u : Interaction) (f : R) (w : ℝ) (h : R) :
    region.calculus.value (fixed w h) (generator u f) =
      region.calculus.value (flat h) (generator u f) := by
  have he : region.read (flat h) halfDensity = 1 := by
    apply eval_ext
    intro x
    rw [read_halfDensity,map_one]
    change Real.sqrt (Real.sqrt (eval x (det (delta : Tensor R)))) = 1
    simp [det,delta]
  change avg (region.read (fixed w h) _) = avg (region.read (flat h) _)
  simp only [generator,smearedHalf,map_mul,Region.read_const,fixed_half,he,mul_one]
  exact same_scalar_integral u f rfl

def curve (w : ℝ) (h : R) (t : ℝ) : Q :=
  HJ.rescale (4/3*t) (fixed w (Real.exp (-t) • h))

theorem curve_metric (w : ℝ) (h : R) (t : ℝ) :
    (g (curve w h t)).q = Real.exp (4/3*t) • (g (base w)).q := rfl

theorem curve_scalar (w : ℝ) (h : R) (t : ℝ) :
    phi (curve w h t) = Real.exp (-t) • h := rfl

theorem curve_theta (w : ℝ) (h : R) (t : ℝ) :
    region.calculus.value (curve w h t) Chern.label = w := by
  have e := finite_weight (4/3*t) (fixed w (Real.exp (-t) • h)) Chern.weight_zero
  rw [ofLabel_eval,ofLabel_eval,fixed_theta,zero_mul,Real.exp_zero,one_mul] at e
  unfold curve
  rw [e]

theorem curve_top (u : Interaction) (f : R) (w : ℝ) (h : R) (t : ℝ) :
    region.calculus.value (curve w h t) (generator u f) =
      region.calculus.value (Stationary.curve h t) (generator u f) := by
  have e := finite_weight (4/3*t) (fixed w (Real.exp (-t) • h)) (Half.generator_weight u f)
  have d := finite_weight (4/3*t) (flat (Real.exp (-t) • h)) (Half.generator_weight u f)
  rw [ofLabel_eval,ofLabel_eval,same_generator] at e
  exact e.trans d.symm

private theorem scalar_line (w : ℝ) (h : R) (a : L) :
    ContinuousAt (fun t : ℝ => region.calculus.value (fixed w (t • h)) a) 0 := by
  apply HasDerivAt.continuousAt
  have hd := region.calculus.dval (fixed w 0) (pack (0,h)) a
  apply hd.congr_of_eventuallyEq
  filter_upwards [move_line (fixed w 0) (0,h) (fun i j => rfl)] with r hr
  have he : fixed w (r • h) = region.calculus.vary (fixed w 0) (pack (0,h)) r := by
    apply Subtype.ext
    change (fixed w (r • h)).val = (region.move (fixed w 0) (pack (0,h)) r).val
    rw [hr]
    funext j
    rcases j with _ | ⟨i,j⟩
    · change r • h = 0 + r • h
      rw [zero_add]
    · change (g (base w)).q i j = (g (base w)).q i j + r • (0:R)
      rw [smul_zero,add_zero]
  rw [he]

theorem low_limit {a : L} (ha : Low a) (w : ℝ) (h : R) :
    Tendsto (fun t => region.calculus.value (curve w h t) a) atTop (𝓝 0) := by
  obtain ⟨d,hd,e⟩ := ha
  have hs (t : ℝ) : region.calculus.value (curve w h t) a =
      Real.exp (d*(4/3)*t) * region.calculus.value (fixed w (Real.exp (-t) • h)) a := by
    rw [mul_assoc]
    exact finite_weight _ _ e
  simp only [hs]
  have small : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have ht := (scalar_line w h a).tendsto.comp small
  have hd' : Tendsto (fun t : ℝ => Real.exp (d*(4/3)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show d*(4/3) < 0 by linarith))
  simpa only [Function.comp_def,zero_mul] using hd'.mul ht

#print axioms same_scalar_integral
#print axioms curve_theta
#print axioms curve_top
#print axioms low_limit
end ADM.Quantum.GravStationary
