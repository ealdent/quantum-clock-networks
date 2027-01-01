import TorusCanonicalKickPair

/-! # Bounded-length ordered words in a finite part of a scheduled family -/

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

/-- One operation. The label selects the profile and component. -/
structure Shot (ι : Type) (a : ℝ) where
  label : ι
  time : Reading a
  position : X
  strength : ℝ

variable {ι : Type} {d : ι → ℝ} (p : ∀ i, Profile (d i)) (b : ι → Slot)
  (I : Finset ι) (C : ℝ)

def allowed (I : Finset ι) (C : ℝ) (Z : Set X) (L : List (Shot ι a)) : Prop :=
  ∀ u ∈ L, u.label ∈ I ∧ u.position ∈ Z ∧ |u.strength| ≤ C

def freeWord (s c : ℝ) (L : List (Shot ι a)) : Device :=
  (L.map fun u => Fock.Pulse.localUnitary (p u.label) (b u.label)
    u.strength (epoch s c u.time) u.position).prod

def fireWord (N : ℕ) (h : ℝ) (β : ScaleTT.Frame) (L : List (Shot ι a)) : End :=
  (L.map fun u => M.fire N (p u.label) (b u.label) u.position h β u.time u.strength).prod

theorem fireWord_unitary :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (N : ℕ) (β : ScaleTT.Frame) (L : List (Shot ι a)),
      M.fireWord p b N h β L ∈ unitary End := by
  filter_upwards [M.fire_unitary] with h hh N β L
  induction L with
  | nil => exact (unitary End).one_mem
  | cons u L ih =>
    exact (unitary End).mul_mem (hh N (p u.label) (b u.label) u.position β u.time u.strength) ih

theorem freeWord_unitary (s c : ℝ) (L : List (Shot ι a)) :
    freeWord p b s c L ∈ unitary Device := by
  induction L with
  | nil => exact (unitary Device).one_mem
  | cons u L ih =>
    exact (unitary Device).mul_mem (Fock.Pulse.localUnitary_mem
      (p u.label) (b u.label) u.strength (epoch s c u.time) u.position) ih

theorem free_reachable (s c a : ℝ) (hZ : IsCompact Z) (hK : IsCompact K) (n : ℕ) :
    ∃ Y : Set Fock.Space, IsCompact Y ∧ ∀ x ∈ K, ∀ L : List (Shot ι a), L.length ≤ n →
      allowed I C Z L → freeWord p b s c L x ∈ Y := by
  induction n with
  | zero =>
    refine ⟨K,hK,fun x hx L hl _ => ?_⟩
    have hn : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst L
    exact hx
  | succ n ih =>
    obtain ⟨Y,hY,hy⟩ := ih
    choose W hW hw using fun i => free_step (p i) (b i) s c a C hZ hY
    refine ⟨K ∪ ⋃ i ∈ I, W i,hK.union (I.isCompact_biUnion fun i _ => hW i),
      fun x hx L hl ha => ?_⟩
    cases L with
    | nil => exact Or.inl hx
    | cons u L =>
      obtain ⟨hi,hz,hr⟩ := ha u List.mem_cons_self
      have ht := hy x hx L (Nat.le_of_succ_le_succ hl)
        (fun v hv => ha v (List.mem_cons_of_mem _ hv))
      exact Or.inr (mem_iUnion₂.mpr ⟨u.label,hi,hw u.label _ ht u.time u.position hz u.strength hr⟩)

/-- Each factor acts on the output of the factors to its right. The same schedule works
for all n, with the error threshold allowed to depend on n and the finite label set. -/
theorem fire_words {N : ℝ → ℕ} (hs : ∀ i ∈ I, M.Fires (p i) (b i) N)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) (n : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ L : List (Shot ι a), L.length ≤ n → allowed I C Z L →
        ‖M.fireWord p b (N h) h β L (M.state h x) - M.state h (freeWord p b s c L x)‖ < ε := by
  induction n generalizing ε with
  | zero =>
    refine Eventually.of_forall fun h β _ x _ L hl _ => ?_
    have hn : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst L
    simpa [fireWord,freeWord] using he
  | succ n ih =>
    obtain ⟨Y,hY,hy⟩ := free_reachable p b I C s c a hZ hK n
    filter_upwards [M.probe_control,ih (half_pos he),
      (eventually_all_finset I).mpr fun i hi => hs i hi C hZ hY (half_pos he)]
      with h hsa hr hf β hm x hx L hl ha
    cases L with
    | nil => simpa [fireWord,freeWord] using he
    | cons u L =>
      obtain ⟨hi,hz,hamp⟩ := ha u List.mem_cons_self
      have hlen : L.length ≤ n := Nat.le_of_succ_le_succ hl
      have ht : allowed I C Z L := fun v hv => ha v (List.mem_cons_of_mem _ hv)
      simp only [fireWord,freeWord,List.map_cons,List.prod_cons,ContinuousLinearMap.mul_apply]
      exact (M.append_bound (hsa (N h) (p u.label) (b u.label) u.position β u.time).1
        u.strength (M.fireWord p b (N h) h β L (M.state h x)) (freeWord p b s c L x)).trans_lt
        ((add_lt_add (hr β hm x hx L hlen ht) (hf u.label hi β hm _ (hy x hx L hlen ht)
          u.time u.position hz u.strength hamp)).trans_eq (add_halves _))

#print axioms fireWord_unitary
#print axioms freeWord_unitary
#print axioms free_reachable
#print axioms fire_words

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
