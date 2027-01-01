import SliceSymbolMetric
import TorusPacketOrbit
import TorusClipInvariant
import TorusOsgoodSample

/-! # Pointwise metric of the infinite clipped chart and its translation action -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (R Point eval axis avg avg_apply avg_translate translate eval_translate)
open TorusAtlas (Atlas Ball weaken cutoff includeFinite project)
open TorusAtlas.Clip (Window Labels domain data data_mem time time_mem compact compactSet
  mem_compactSet compact_subset uniform_sections)
open LatticeChart (shifted shifted_scale shifted_add shifted_delta)
open AntiWick (Invariant turn)
open AntiWick.Infinite (neutral physical operator Space End)
open AntiWick.Infinite.Packet (circle orbit orbit_bound orbit_continuous orbit_invariant husimi husimi_orbit)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a : ℝ} {u : Atlas s c}

open LatticeCharge (Site)
open TorusAtlas.Clip (shift_coordinates turned)
open Sharp.Free.Clock (point point_mem point_cont)

def weakEntry (u : Atlas s c) (x : Point) (i k : I) (d : TorusAtlas.State) : ℝ :=
  eval x (u.qw d i k)

theorem weakEntry_cont (w : Window u a) (x : Point) (i k : I) :
    ContinuousOn (weakEntry u x i k) (compactSet s a) := by
  intro d hd
  have hc := (u.analytic_qw (w.inside d (compact_subset s a hd)) x i k).continuousAt
  exact (hc.comp (f := fun y : TorusAtlas.State => (y,x))
    (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

theorem cut_limit (w : Window u a) (x : Point) (i k : I) {d : TorusAtlas.State} (hd : d ∈ domain s a) :
    Tendsto (fun S : Finset Site => eval x (u.q (cutoff S d) i k)) atTop
      (𝓝 (eval x (u.q d i k))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform_sections (weakEntry_cont w x i k) ε hε] with S hS
  exact hS d hd

theorem finite_shift {S : Finset Site} (v : Point) {d e : TorusAtlas.State}
    (hd : Ball s u.t d) (he : Ball s u.t e)
    (hk : project S e = TorusQuantum.action v (project S d)) :
    u.q (cutoff S e) = shifted v (u.q (cutoff S d)) := by
  have hx := (shift_coordinates (u:=u) (e:=project S d) (f:=project S e)
    v (hd.truncate S) (he.truncate S) hk).1
  change u.q (includeFinite S (project S e)) = shifted v (u.q (includeFinite S (project S d)))
  have h₁ : (includeFinite S (project S e)).1 = (includeFinite S (project S d)).1 := by
    rw [hk]; rfl
  rw [u.physical_metric,u.physical_metric,shifted_scale,shifted_add,shifted_delta,hx,h₁]

theorem infinite_shift (w : Window u a) (v : Point) {d e : TorusAtlas.State}
    (hd : d ∈ domain s a) (he : e ∈ domain s a)
    (hk : ∀ S, project S e = TorusQuantum.action v (project S d)) :
    u.q e = shifted v (u.q d) := by
  funext i k
  apply TorusSpace.eval_ext
  intro x
  change eval x (u.q e i k) = eval (x + v) (u.q d i k)
  refine tendsto_nhds_unique (cut_limit w x i k he) ((cut_limit w (x + v) i k hd).congr ?_)
  intro S
  rw [finite_shift v (w.inside d hd) (w.inside e he) (hk S)]
  rfl

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

def value (x : Point) (i k : I) (z : Labels) : ℝ := eval x (SymbolMetric.metric β ρ w h t z i k)

theorem value_cont (x : Point) (i k : I) : Continuous (value β ρ w h t x i k) :=
  (weakEntry_cont w x i k).comp_continuous
    ((point_cont β ρ w t).comp (continuous_const.smul continuous_id))
    (fun z => point_mem β ρ w t (Real.sqrt h • z))

theorem value_bounded (x : Point) (i k : I) :
    ∃ C : ℝ, ∀ z, |value β ρ w h t x i k z| ≤ C := by
  obtain ⟨C,hC⟩ := (compact s a).exists_bound_of_continuousOn (weakEntry_cont w x i k)
  exact ⟨C,fun z => (Real.norm_eq_abs _).ge.trans
    (hC _ (point_mem β ρ w t (Real.sqrt h • z)))⟩

theorem metric_turn (j : I) (τ : ℝ) (z : Labels) :
    SymbolMetric.metric β ρ w h t (turn (AntiWick.Infinite.component j) τ z) =
      shifted (τ • axis j) (SymbolMetric.metric β ρ w h t z) := by
  have e : Real.sqrt h • turn (AntiWick.Infinite.component j) τ z =
      turn (AntiWick.Infinite.component j) τ (Real.sqrt h • z) := by
    funext i
    simp only [turn,Pi.smul_apply,mul_smul_comm]
  unfold SymbolMetric.metric point
  rw [e]
  exact infinite_shift w _ (data_mem β ρ w.pos (time_mem w.pos s (s+t)) _ _)
    (data_mem β ρ w.pos (time_mem w.pos s (s+t)) _ _) fun S =>
      turned (Osgood.unitFrame β) ρ w.pos S (time s a (s+t)) j τ (Real.sqrt h • z)

#print axioms metric_turn
#print axioms value_bounded
end ADM.Slice.NeutralPoint
