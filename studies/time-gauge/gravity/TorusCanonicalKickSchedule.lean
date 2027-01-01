import TorusCanonicalKickLimit

/-! # A single physical cutoff for all compact tests of a countable program -/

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
variable {s c a ε C δ σ : ℝ} {K : Set Fock.Space} {Z : Set X}
namespace Measurement
variable (M : Measurement s c a)

/-- Accuracy for one packet and its translates. The scale N is chosen before
the bounds on positions and strengths and the compact set of input vectors. -/
def Fires (p : Profile δ) (b : Slot) (N : ℝ → ℕ) : Prop :=
  ∀ C : ℝ, ∀ {Z : Set X} {K : Set Fock.Space} {ε : ℝ},
    IsCompact Z → IsCompact K → 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ y ∈ Z, ∀ l : ℝ, |l| ≤ C →
        M.fireGap (N h) p b y h β t l x < ε

def fixedGap (N : ℕ) (p : Profile δ) (b : Slot) (y : X) (h : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (l : ℝ) (x : Fock.Space) : ℝ :=
  ‖M.fire N p b y h β t l (M.state h x) -
    M.state h (kick l (Fock.Bounded.meter N p b (epoch s c t) y) x)‖

theorem fixedGap_lip {N : ℕ} {p : Profile δ} {b : Slot} {y : X} {h : ℝ}
    {β : ScaleTT.Frame} {t : Reading a}
    (hh : IsSelfAdjoint (M.probe N p b y h β t)) (l : ℝ) (x v : Fock.Space) :
    M.fixedGap N p b y h β t l x ≤ M.fixedGap N p b y h β t l v + 2 * dist x v := by
  let J := (M.state h).toContinuousLinearMap
  exact Kick.gap_lip (P:=M.fire N p b y h β t l ∘L J)
    (Q:=J ∘L kick l (Fock.Bounded.meter N p b (epoch s c t) y))
    (fun u => (kick_norm l hh (M.state h u)).trans ((M.state h).norm_map u))
    (fun u => ((M.state h).norm_map _).trans (kick_norm l (meter_sa ..) u)) x v

/-- A countable family of fixed profiles and slots can share a single cutoff.
The bound on pulse strength and position at diagonal level n is n. -/
theorem fire_schedule {d : ℕ → ℝ} (p : ∀ i, Profile (d i)) (b : ℕ → Slot) (hc : c ≠ 0) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop ∧ ∀ i, M.Fires (p i) (b i) N := by
  classical
  letI := physical_countable
  letI : SecondCountableTopology Fock.Space :=
    (M.state 0).isometry.isEmbedding.secondCountableTopology
  let I := ℕ × X × ℝ × {β : ScaleTT.Frame // Pair.Matched s β} × Reading a
  let ok := fun (n : ℕ) h (u : I) =>
    u.1 ≤ n ∧ ‖u.2.1‖ ≤ (n:ℝ) ∧ |u.2.2.1| ≤ (n:ℝ) ∧
    IsSelfAdjoint (M.probe n (p u.1) (b u.1) u.2.1 h u.2.2.2.1.val u.2.2.2.2)
  let E := fun n h (u : I) x => if ok n h u then
    M.fixedGap n (p u.1) (b u.1) u.2.1 h u.2.2.2.1.val u.2.2.2.2 u.2.2.1 x else 0
  have hl : ∀ n h u x v, E n h u x ≤ E n h u v + 2 * dist x v := by
    intro n h u x v
    unfold E
    by_cases ho : ok n h u
    · rw [if_pos ho,if_pos ho]
      exact M.fixedGap_lip ho.2.2.2 _ x v
    rw [if_neg ho,if_neg ho]
    positivity
  have hp : ∀ n x, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, E n h u x < ε := by
    intro n x ε he
    filter_upwards [(eventually_all_finset (Finset.range (n+1))).mpr fun i _ =>
      M.fire_fixed n (p i) (b i) n hc (isCompact_closedBall (0:X) n)
        (isCompact_singleton (x:=x)) he] with h hh u
    unfold E
    split_ifs with ho
    · exact hh u.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le ho.1)) _
        u.2.2.2.1.property x rfl u.2.2.2.2 u.2.1
        (by rw [_root_.Metric.mem_closedBall,dist_zero_right]; exact ho.2.1)
        u.2.2.1 ho.2.2.1
    exact he
  obtain ⟨N,hN,hclose⟩ := chooseScale E hl hp
  refine ⟨N,hN,?_⟩
  intro i C Z K ε hZ hK he
  obtain ⟨R,hR⟩ := hZ.exists_bound_of_continuousOn continuous_id.continuousOn
  have hreal : Tendsto (fun h => (N h:ℝ)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [M.probe_control,hclose K hK _ (half_pos he),hN.eventually (eventually_ge_atTop i),
    hreal.eventually (eventually_ge_atTop C),hreal.eventually (eventually_ge_atTop R),
    hN.eventually (Kick.cutoff_epoch (p i) (b i) s c a C hZ hK (half_pos he))]
    with h hsa hh hi hl hr hf β hm x hx t y hy l hamp
  let u : I := (i,y,l,⟨β,hm⟩,t)
  have hok : ok (N h) h u := ⟨hi,(hR y hy).trans hr,hamp.trans hl,(hsa (N h) (p i) (b i) y β t).1⟩
  have hg := hh u x hx
  rw [show E (N h) h u x = M.fixedGap (N h) (p i) (b i) y h β t l x from if_pos hok] at hg
  exact (M.fireGap_bound (N h) (p i) (b i) y h β t l x).trans_lt
    ((add_lt_add hg (hf x hx t y hy l hamp)).trans_eq (add_halves _))

theorem fire_pair (p : Profile δ) (q : Profile σ) (b d : Slot) (hc : c ≠ 0) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop ∧ M.Fires p b N ∧ M.Fires q d N := by
  let radii : ℕ → ℝ := fun i => Nat.casesOn i δ (fun _ => σ)
  let probes : ∀ i, Profile (radii i) := fun i => Nat.casesOn (motive:=fun j => Profile (radii j))
    i p (fun _ => q)
  let slots : ℕ → Slot := fun i => Nat.casesOn i b (fun _ => d)
  obtain ⟨N,hN,hn⟩ := M.fire_schedule probes slots hc
  exact ⟨N,hN,hn 0,hn 1⟩

#print axioms fixedGap_lip
#print axioms fire_schedule
#print axioms fire_pair

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
