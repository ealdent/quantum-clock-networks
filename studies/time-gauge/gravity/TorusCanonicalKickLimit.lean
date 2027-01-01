import TorusCanonicalKickFixed

/-! # Removing the auxiliary number cutoff uniformly over compact translated probes -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral End)
open ADM.Slice (X kick kick_norm kick_unitary kick_intertwine)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Bounded (meter_sa meter_uniform meterBound)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

namespace Kick
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem gap_lip {P Q : E →L[ℂ] G} (hp : ∀ x, ‖P x‖ = ‖x‖) (hq : ∀ x, ‖Q x‖ = ‖x‖)
    (x y : E) : ‖P x - Q x‖ ≤ ‖P y - Q y‖ + 2 * dist x y := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P y) _).trans ?_
  refine (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (Q y) _)).trans_eq ?_
  rw [← map_sub P, hp, ← map_sub Q, hq, norm_sub_rev y x, dist_eq_norm]
  ring

theorem cutoff_compact {f : Fock.Mode → ℂ} (hf : Summable (fun i => ‖f i‖ ^ 2))
    (h0 : ∀ i, f (0,i) = 0) (C : ℝ) {K : Set Fock.Space} {ε : ℝ}
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ K, ∀ l : ℝ, |l| ≤ C →
      ‖kick l (Fock.Bounded.B N f hf h0) x - Fock.Pulse.U f hf h0 l x‖ < ε := by
  obtain ⟨S,_,hS,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  filter_upwards [(eventually_all_finite hS).mpr fun y _ =>
    _root_.Metric.tendstoUniformlyOn_iff.mp (Fock.Pulse.U_uniform hf h0 (C+1) y) _ (half_pos he)]
    with N hn x hx l hl
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov hx)
  have hh := hn y hy l (abs_lt.mp (hl.trans_lt (lt_add_one _)))
  rw [dist_comm,dist_eq_norm] at hh
  exact (gap_lip (kick_norm l (Fock.Bounded.B_sa N hf h0)) (Fock.Pulse.U_norm hf h0 l)
    x y).trans_lt (by linarith only [hh,_root_.Metric.mem_ball.mp hd])

theorem cutoff_epoch {δ ε : ℝ} (p : Profile δ) (b : Slot) (s c a C : ℝ)
    {Z : Set X} {K : Set Fock.Space} (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ K, ∀ t : Reading a, ∀ y ∈ Z, ∀ l : ℝ, |l| ≤ C →
      ‖kick l (Fock.Bounded.meter N p b (Measurement.epoch s c t) y) x -
        Fock.Pulse.localUnitary p b l (Measurement.epoch s c t) y x‖ < ε := by
  obtain ⟨W,hW,hw⟩ := launch_compact s c a hZ hK
  have hnorm (t : ℝ) (v : Fock.Space) : ‖Fock.flow t v‖ = ‖v‖ := by
    rw [← Fock.incl.norm_map,Fock.flow_apply]
    exact (Fock.time _).norm_map (Fock.incl v)
  filter_upwards [cutoff_compact (packet_sum p b 0 0) (packet_zero p b 0 0) C hW he]
    with N hn x hx t y hy l hl
  rw [origin,Fock.Pulse.localUnitary_at_origin,← map_sub,hnorm,← map_sub,LinearIsometry.norm_map]
  exact hn _ (hw t y hy x hx) l hl

#print axioms gap_lip
#print axioms cutoff_compact
#print axioms cutoff_epoch
end Kick

variable {s c a ε C δ σ : ℝ} {K : Set Fock.Space} {Z : Set X}
namespace Measurement
variable (M : Measurement s c a)

def fireGap (N : ℕ) (p : Profile δ) (b : Slot) (y : X) (h : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (l : ℝ) (x : Fock.Space) : ℝ :=
  ‖M.fire N p b y h β t l (M.state h x) -
    M.state h (Fock.Pulse.localUnitary p b l (epoch s c t) y x)‖

theorem fireGap_bound (N : ℕ) (p : Profile δ) (b : Slot) (y : X) (h : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (l : ℝ) (x : Fock.Space) :
    M.fireGap N p b y h β t l x ≤
      ‖M.fire N p b y h β t l (M.state h x) -
        M.state h (kick l (Fock.Bounded.meter N p b (epoch s c t) y) x)‖ +
      ‖kick l (Fock.Bounded.meter N p b (epoch s c t) y) x -
        Fock.Pulse.localUnitary p b l (epoch s c t) y x‖ := by
  unfold fireGap
  refine (norm_sub_le_norm_sub_add_norm_sub _ (M.state h (kick l
    (Fock.Bounded.meter N p b (epoch s c t) y) x)) _).trans_eq ?_
  rw [← map_sub,LinearIsometry.norm_map]

theorem fire_limit (p : Profile δ) (b : Slot) (C : ℝ) (hc : c ≠ 0)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ y ∈ Z, ∀ l : ℝ, |l| ≤ C →
        M.fireGap N p b y h β t l x < ε := by
  filter_upwards [Kick.cutoff_epoch p b s c a C hZ hK (half_pos he)] with N hn
  filter_upwards [M.fire_fixed N p b C hc hZ hK (half_pos he)] with h hh β hm x hx t y hy l hl
  exact (M.fireGap_bound N p b y h β t l x).trans_lt
    ((add_lt_add (hh β hm x hx t y hy l hl) (hn x hx t y hy l hl)).trans_eq (add_halves _))

#print axioms fire_limit

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
