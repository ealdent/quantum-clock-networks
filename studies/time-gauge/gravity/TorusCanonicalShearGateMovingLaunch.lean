import TorusCanonicalShearGateMovingCenter

/-! # Varying kicks on a fixed finite occupation -/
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

variable {p' : ℝ → ℝ} (htend : Tendsto p' (𝓝[>] 0) (𝓝 p))
include htend


theorem Ray.moving_launch (r : Ray u a j p T ε γ) (ha : 0 < a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Localized (Motion.label β ρ γ 0) (fun h => pulse a ρ j h (p' h) vacuum) := by
  have h₀ : Localized (Motion.label β ρ γ 0)
      (fun h => ADM.Slice.Kick.packet ρ j h (p' h)) := by
    simp_rw [r.label β ρ,packet_start]
    exact AntiWick.Infinite.Packet.Shear.moving_seat j
      ((show Continuous (ADM.Slice.Kick.start ρ) by unfold ADM.Slice.Kick.start;fun_prop).continuousAt.tendsto.comp htend)
  refine AntiWick.Infinite.Packet.Capped.localized_of_close h₀
    (fun _ _ => (pulse_norm _ _ _ _ _ _).trans vacuum_unit) ?_
  have ht : Tendsto (fun h : ℝ => Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have hv := htend.abs.mul (ht.const_mul (ADM.Slice.Kick.price a ρ))
  rw [mul_zero,mul_zero] at hv
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hv
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [norm_sub_rev]
  exact pulse_close ha ρ j hh (p' h)

open MeasureTheory
open AntiWick.Infinite.Packet (Labels Controls)
open Spectator (twist leaves twist_pulse twist_inner shear_only twist_vacuum)

theorem moving_rest (D : Twist) (hd : D.leaves (.inl j)) (q : Ray u a j p T ε γ) (ha : 0 < a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Localized (Motion.label β ρ γ 0) (fun h => D.op (pulse a ρ j h (p' h) vacuum)) := by
  classical
  have hv := q.moving_launch htend ha β ρ
  have hS (x : ↥neutral) : ‖D.op x‖ = ‖x‖ := D.norm_op x
  have ho := fixed_localized ((hS vacuum).trans vacuum_unit)
  refine ⟨fun h hh => (hS _).trans (hv.unit h hh),?_⟩
  intro U hU η hη
  let α := Motion.label β ρ γ 0
  have hα (k : AllMode) (hk : k ≠ .inl j) : α k = 0 := by
    rw [show α = _ from q.label β ρ]
    exact Pi.single_eq_of_ne hk _
  have hα' (i : Site) (b : Bool) : α (.inr (i,b)) = 0 :=
    hα _ (by intro e;cases e)
  rw [nhds_pi] at hU
  obtain ⟨J,V,hv',hsub⟩ := Filter.mem_pi'.mp hU
  choose d hdp hfit using fun k => Metric.mem_nhds_iff.mp (hv' k)
  let K := J.erase (.inl j)
  have hs : ∀ y : Labels, y ∈ box {.inl j} α d → y ∈ box K 0 d → y ∈ U := by
    intro y hy hz
    apply hsub
    intro k hk
    apply hfit k
    by_cases e : k = .inl j
    · exact hy k (Finset.mem_singleton.mpr e)
    · have h := hz k (Finset.mem_erase.mpr ⟨e,hk⟩)
      change dist (y k) (α k) < d k
      rw [hα k e]
      exact h
  filter_upwards [hv.control _ (box_mem {.inl j} α hdp) _ (half_pos hη),
    ho.control _ (box_mem K 0 hdp) _ (half_pos hη), self_mem_nhdsWithin]
    with h h₁ h₂ hh g hg hb _ _ he
  let A := miss {.inl j} α hα' d h
  let B := miss K 0 (fun _ _ => rfl) d h
  let Vh := pulse a ρ j h (p' h)
  have hA : Commute (D.op) A.act :=
    shear_only D hd A (fun k hk => miss_ignores _ _ _ _ _ (by simpa using hk.symm))
  have hB := shear_comm a ρ j h B (miss_ignores _ _ _ _ _ (Finset.notMem_erase _ _))
  have hsum (z : Labels) : g z ≤ A.value z + B.value z := by
    have hub := (le_abs_self _).trans (hb z)
    simp only [A,B,miss]
    split
    · rename_i hx
      split
      · rename_i hy
        rw [he z (hs _ hx hy),add_zero]
      · simpa using hub
    · split <;> linarith only [hub]
  refine (box_bound A B _ hg hb hsum).trans ?_
  have h₃ : (⟪D.op (Vh vacuum),A.act (D.op (Vh vacuum))⟫_ℂ).re ≤ η/2 := by
    rw [← ContinuousLinearMap.mul_apply A.act (D.op),hA.eq.symm,ContinuousLinearMap.mul_apply,twist_inner]
    exact miss_good hα' h₁
  have h₄ : (⟪D.op (Vh vacuum),B.act (D.op (Vh vacuum))⟫_ℂ).re ≤ η/2 := by
    have hcomm := twist_pulse D hd a ρ h (p' h)
    unfold Vh
    rw [← ContinuousLinearMap.mul_apply,hcomm.eq,ContinuousLinearMap.mul_apply,
      ADM.Slice.Kick.invisible ha ρ j hh (p' h) hB]
    exact miss_good (fun _ _ => rfl) h₂
  exact (add_le_add h₃ h₄).trans_eq (add_halves η)


theorem moving_ket (q : Ray u a j p T ε γ) (ha : 0 < a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {μ : AllOcc} (hm : momentum μ = 0) (hj : .inl j ∉ μ) :
    Localized (Motion.label β ρ γ 0)
      (fun h => pulse a ρ j h (p' h) (AntiWick.Infinite.ket μ hm)) := by
  let r : Fluct.Rest (Sum.inl j) := ⟨μ,hj⟩
  have he (h : ℝ) : (twist r hm).op (pulse a ρ j h (p' h) vacuum) =
      pulse a ρ j h (p' h) (AntiWick.Infinite.ket μ hm) := by
    rw [← ContinuousLinearMap.mul_apply,(twist_pulse _ (leaves r hm) a ρ h (p' h)).eq,
      ContinuousLinearMap.mul_apply,twist_vacuum]
  simpa only [he] using moving_rest htend _ (leaves r hm) q ha β ρ


theorem moving_pre (q : Ray u a j p T ε γ) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (J : Reserve E)
    (R : ℕ) (μ : Multiset WaveMode) :
    AntiWick.Infinite.Packet.Localized (Motion.label β ρ γ 0)
      (fun h => pre J R a ρ j (p' h) h (waveBasis μ)) := by
  simp only [pre_apply,waveBasis_apply,physical_ket]
  apply moving_ket htend q w.pos
  intro hj
  obtain ⟨k,_,b,h⟩ := occupation_inside J R μ (Finset.Subset.refl _) _ hj
  cases h

theorem moving_one (q : Ray u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      ‖sampleAt w β ρ j h t (pre J R a ρ j (p' h) h (waveBasis μ)) -
        (pointer u a γ j t:ℂ) • pre J R a ρ j (p' h) h (waveBasis μ)‖ < δ := by
  filter_upwards [Readout.strong q.segment w hb (moving_pre htend q w β ρ J R μ) j δ hδ]
    with h he t ht
  rw [sampleAt,observe_apply,← (clockU (atPlanck β h) ρ w t).norm_map (_ - _),map_sub,
    LinearIsometryEquiv.apply_symm_apply,map_smul]
  exact lt_of_abs_lt (he t ht)


#print axioms moving_one
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
