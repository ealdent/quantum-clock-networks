import SliceFluxSetting

/-! # Pairwise separation with arbitrarily small masks and positive steps -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (Space ground embed ground_norm)
variable {V U : R} {x y : Space} {c d : ℝ} {k : Spacelike V}

theorem works_of_sweep (s : Setting) (k : Spacelike V) (hx : ‖x‖=1)
    (h : admissible c T s.first s.second)
    (he : |sweep k x s.port c (s.detector T) (amount s.first) (amount s.second)| < 8) :
    s.Works c T := by
  refine ⟨h,?_⟩
  have hp : Spacelike (s.target c T).1 := h.final
  rw [← reading_eq hp k hx]
  exact he

theorem sweep_tail (h : Charted c T) (k : Spacelike V) (hx : ‖x‖=1)
    (b u : Bool) (q : Center) (l : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, (Setting.mk b u q l n m).Works c T := by
  have he := small_sweep (a:=start T b q l) (i:=(band b,u)) h hx
    (base_small h.space k hx (band b,u) q l)
  filter_upwards [he] with n hn
  filter_upwards [hn.2] with m hm
  exact works_of_sweep _ k hx hm.1 hm.2

theorem separating_setting (h : Charted c T) (g : Charted d U)
    (hne : ¬ (c = d ∧ T = U)) (N : ℕ) :
    ∃ s : Setting, N ≤ s.width ∧ N ≤ s.first ∧ N ≤ s.second ∧
      s.Works c T ∧ s.Works d U ∧ s.prob c T ≠ s.prob d U := by
  obtain ⟨b,u,q,hf⟩ := distinguish h g h.space ground_norm ground_norm hne
  obtain ⟨l,hl,hl'⟩ := (hf.and_eventually (eventually_ge_atTop N)).exists
  have ha := sweep_tail h h.space ground_norm b u q l
  have hb := sweep_tail g h.space ground_norm b u q l
  obtain ⟨n,hn,hn',hn₁,hn₂⟩ := (hl.and_eventually
    ((eventually_ge_atTop N).and (ha.and hb))).exists
  obtain ⟨m,hm,hm',hm₁,hm₂⟩ := (hn.and_eventually
    ((eventually_ge_atTop N).and (hn₁.and hn₂))).exists
  refine ⟨⟨b,u,q,l,n,m⟩,hl',hn',hm',hm₁,hm₂,?_⟩
  rw [← hm₁.readout h.space ground_norm,← hm₂.readout h.space ground_norm]
  exact hm.2.2
#print axioms works_of_sweep
#print axioms sweep_tail
#print axioms separating_setting

end ADM.Slice.GraphFlux.ProperNormal
