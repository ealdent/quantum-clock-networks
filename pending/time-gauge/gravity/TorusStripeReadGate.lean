import TorusStripeReadOrbit

/-! # Invariant control of arbitrary finite neighborhoods of an orbit -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

namespace Control

def cut (δ : ℝ) (v y : Mode S → ℂ) : ℝ :=
  Real.smoothTransition (δ^2 - ∑ k, ‖v k-y k‖^2)

theorem cut_smooth (δ : ℝ) (v : Mode S → ℂ) : ContDiff ℝ 2 (cut δ v) := by
  have hh : ContDiff ℝ 2 (fun y : Mode S → ℂ => ∑ k, ‖v k - y k‖^2) :=
    ContDiff.sum fun i _ => (contDiff_const.sub (contDiff_apply ℝ ℂ i)).norm_sq ℝ
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub hh)

theorem cut_small {δ : ℝ} (hδ : 0 < δ) {v y : Mode S → ℂ} (h : cut δ v y ≠ 0) :
    ‖v-y‖ < δ := by
  have hm : ∑ k, ‖v k-y k‖^2 < δ^2 := by
    by_contra! h'
    exact h (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h'))
  apply (pi_norm_lt_iff hδ).mpr
  intro k
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le
    ((Finset.single_le_sum (f:=fun i => ‖v i-y i‖^2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ k)).trans_lt hm)

theorem saturate_recover (hr : 0 < r) {z : Mode S → ℂ} (h : ‖saturate r z‖ < r/2) :
    saturate r z = z := by
  funext i
  have hs : ‖saturate r z i‖ < r/2 := (norm_le_pi_norm _ _).trans_lt h
  have hh : ‖z i‖^2 / r^2 ≤ 1/4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hr)]
    by_contra! h'
    have h₁ := Clip.radial_ge (a:=r) (m:=‖z i‖^2) hr (by linarith)
    have h₂ := pow_lt_pow_left₀ hs (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [saturate,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h₂
    linarith
  rw [saturate,Clip.inner hh,one_smul]

theorem bump {U : Set Labels} (hu : U ∈ 𝓝 α) :
    ∃ (S : Finset Site) (r : ℝ) (g : (Mode S → ℂ) → ℝ), 0 < r ∧ ContDiff ℝ 2 g ∧
      (∀ z : Labels, 0 ≤ g (saturate r (z ∘ embed S))) ∧
      0 < g (saturate r (α ∘ embed S)) ∧
      ∀ z : Labels, g (saturate r (z ∘ embed S)) ≠ 0 → z ∈ U := by
  obtain ⟨S,δ,hδ,he⟩ := Packet.centered_cylinder hu
  let v := α ∘ embed S
  let r := 2 * (‖v‖ + δ)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨S,r,cut δ v,hr,cut_smooth δ v,fun _ => Real.smoothTransition.nonneg _,?_,?_⟩
  · have hv : ‖v‖ < r/2 := by unfold r; linarith
    change 0 < cut δ v (saturate r v)
    rw [saturate_eq hr hv,cut]
    apply Real.smoothTransition.pos_of_pos
    simpa using sq_pos_of_pos hδ
  · intro z hz
    have hd := cut_small hδ hz
    have hl : ‖saturate r (z ∘ embed S)‖ < r/2 := by
      have h := norm_le_norm_sub_add (saturate r (z ∘ embed S)) v
      rw [norm_sub_rev] at h
      unfold r
      linarith
    rw [saturate_recover hr hl] at hd
    exact he z hd

/-- A zero at the center and value one once the whole orbit misses U. -/
theorem barrier {U : Set Labels} (hu : U ∈ 𝓝 α) :
    ∃ (S : Finset Site) (P : Probe (Mode S)) (B : Detector), BddTwo P ∧
      B.Lifts (embed S) P ∧ B.value α = 0 ∧ (∀ z, 0 ≤ B.value z) ∧
      ∀ A : Labels → Prop, (∀ j t z, A z → A (turn (AntiWick.Infinite.component j) t z)) →
        (∀ z ∈ U, ¬ A z) → ∀ z, A z → B.value z = 1 := by
  obtain ⟨S,r,g,hr,hg,hn,hp,hs⟩ := bump hu
  let f := fun z : Labels => g (saturate r (z ∘ embed S))
  have hf : Continuous f := hg.continuous.comp ((saturate_smooth r).continuous.comp
    (show Continuous (fun z : Labels => z ∘ embed S) from continuous_pi fun i =>
      continuous_apply _))
  have he := orbit_positive hf hn hp
  obtain ⟨q,hq,hx⟩ := orbit_profile (r:=r) (f:=f) hg (fun _ => rfl)
  have hc : ContDiff ℝ 2 (fun z => (1 - q z / Packet.orbit f α)^2) :=
    (contDiff_const.sub (hq.div_const _)).pow 2
  obtain ⟨P,hP,hb⟩ := bounded_cylinder hc hr
  have eq (z) : (P.extend (embed S)).value z = (1-Packet.orbit f z / Packet.orbit f α)^2 := by
    change P.value (z ∘ embed S) = _
    rw [hb,hx z]
  have hi : ∀ j, Invariant (AntiWick.Infinite.component j) (P.extend (embed S)).value := by
    intro j t z
    rw [eq,Packet.orbit_invariant hf j,eq]
  refine ⟨S,P,⟨P.extend (embed S),hi⟩,hP,fun _ => rfl,?_,?_,?_⟩
  · change (P.extend (embed S)).value α = _
    rw [eq,div_self he.ne',sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · intro z
    exact (sq_nonneg _).trans_eq (eq z).symm
  · intro A ha hn z hz
    have hs' : ∀ u, A u → f u = 0 := by
      intro u hu
      by_contra h
      exact hn u (hs u h) hu
    exact (eq z).trans (by rw [orbit_outside ha hs' z hz,zero_div,sub_zero,one_pow])

end Control

#print axioms Control.bump
#print axioms Control.barrier

end ADM.Quantum.TorusAtlas.Stripe
