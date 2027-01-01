import TorusCanonicalShearGateUniformPhase

/-! # A common Einstein chart and observation time for an interval of kicks -/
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

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

namespace Counter
open TorusAtlas.Homogeneous (datum datum_eq datum_zero datum_pure local_trajectory initialSpeed
  reading_exact)
open AntiWick.Infinite.Packet (Localized Shear.label)
open ADM.Slice.Kick (packet_start seat_localized pulse_close error_limit)

open TorusAtlas TorusAtlas.Homogeneous
open scoped ContDiff
variable {d : ℝ} {Γ : ℝ → ℝ → TorusAtlas.State}


structure Fan (u : Atlas s c) (a : ℝ) (j : Fin 5) (d T ε : ℝ)
    (Γ : ℝ → ℝ → TorusAtlas.State) : Prop where
  radius : 0 < d
  rays : ∀ p, |p| ≤ d → Ray u a j p T ε (Γ p)
  continuous : ∀ p t, |p| ≤ d → |t| ≤ T → ContinuousAt (Function.uncurry Γ) (p,t)
  distinct : ∀ p, p ≠ 0 → |p| ≤ d → 0 < rise u a j p

theorem fan (w : Window u a) (j : Fin 5) : ∃ d T ε Γ, Fan u a j d T ε Γ := by
  let e := fun p => project ∅ (datum s j p)
  have he : Continuous e := (project ∅).continuous.comp (by unfold datum; fun_prop)
  have h₀ : includeFinite ∅ (e 0) = (s,0,0) :=
    ((datum_pure s j 0).truncate ∅).trans (datum_zero _ _)
  have hm : Ball s u.t (includeFinite ∅ (e 0)) := by
    rw [h₀]
    exact mem_of_mem_nhds u.near
  have hB : ∀ᶠ y in 𝓝 (e 0), Ball s u.t (includeFinite ∅ y) ∧ ‖(includeFinite ∅ y).2‖ < a/4 :=
    ((includeFinite ∅).continuous.continuousAt.eventually hm.nhds).and
      ((includeFinite ∅).continuous.snd.norm.continuousAt.eventually
        (gt_mem_nhds (by dsimp only; rw [h₀];simpa using (div_pos w.pos (by norm_num : (0:ℝ)<4)))))
  obtain ⟨ε,hε,U,hU,hE,Φ,_,hi,hφ,_,hΦ⟩ := LatticeChart.local_ode_family
    ((flow_smooth u hm).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)) hB
  let Γ := fun p t => includeFinite ∅ (Φ (e p) t)
  let T := min a (ε/2)
  have hT : 0 < T := lt_min w.pos (half_pos hε)
  have ht : T < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hs := opposite_speed u j
  rw [eventually_nhdsWithin_iff] at hs
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp
    ((he.continuousAt.eventually (hU.eventually_mem hE)).and hs)
  have h (p : ℝ) (hp : |p| ≤ d/2) : p ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hp.trans_lt (half_lt_self hd)
  refine ⟨d/2,T,ε,Γ,half_pos hd,?_,?_,?_⟩
  · intro p hp
    have hu := (hD (h p hp)).1
    have q : Trajectory u (datum s j p) ε (Γ p) := by
      refine ⟨hε,?_,fun t ht => (hφ _ hu t ht).2.1,fun _ _ => pure_lift _,?_⟩
      · unfold Γ; rw [hi _ hu]
        exact (datum_pure _ _ _).truncate ∅
      · intro t ht
        have h' := (includeFinite ∅).hasFDerivAt.comp_hasDerivAt t (hφ _ hu t ht).1
        simp only [field,Γ,project_include]
        exact h'
    exact ⟨segment_of_trajectory q (by rw [datum_eq]) hT.le (min_le_left _ _) ht
      (fun t h => (hφ _ hu t (abs_lt.mp (h.trans_lt ht))).2.2.le),q.initial,hT⟩
  · intro p t hp htime
    have h₁ := hΦ.continuousAt (x:=(e p,t))
      (prod_mem_nhds (hU.mem_nhds (hD (h p hp)).1)
        (isOpen_Ioo.mem_nhds (abs_lt.mp (htime.trans_lt ht))))
    exact (includeFinite ∅).continuous.continuousAt.comp
      (h₁.comp (f:=fun z : ℝ×ℝ => (e z.1,z.2)) (x:=(p,t))
        ((he.comp continuous_fst).prodMk continuous_snd).continuousAt)
  · intro p hn hp
    unfold rise
    rw [← mul_sub]
    exact half_pos (abs_pos.mpr (mul_ne_zero (inv_ne_zero w.pos.ne') ((hD (h p hp)).2 hn)))

#print axioms fan
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
