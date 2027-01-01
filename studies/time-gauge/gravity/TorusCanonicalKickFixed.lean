import TorusCanonicalKickCompact

/-! # Fixed-cutoff pulse comparison for an actual neutral measurement -/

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

/-- Exponentiate the installed physical probe. No projection on its output is applied. -/
def fire (N : ℕ) (p : Profile δ) (b : Slot) (y : X) (h : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (l : ℝ) : End :=
  kick l (M.probe N p b y h β t)

theorem fire_unitary :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (N : ℕ) {δ : ℝ} (p : Profile δ) (b : Slot)
      (y : X) (β : ScaleTT.Frame) (t : Reading a) (l : ℝ),
        M.fire N p b y h β t l ∈ unitary End := by
  filter_upwards [M.probe_control] with h hh N δ p b y β t l
  exact kick_unitary l (hh N p b y β t).1

theorem fixed_generator (N : ℕ) (p : Profile δ) (b : Slot) (hc : c ≠ 0)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ y ∈ Z,
        ‖M.probe N p b y h β t (M.state h x) -
          M.state h (Fock.Bounded.meter N p b (epoch s c t) y x)‖ < ε := by
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let B : Z → Device := fun y => Fock.Bounded.meter N p b 0 y.val
  have hb (y) : ‖B y‖ ≤ Fock.Bounded.meterBound N p b := Fock.Bounded.meter_uniform ..
  have cb (v) : Continuous (fun y => B y v) :=
    (meter_continuous N p b 0 v).comp continuous_subtype_val
  filter_upwards [M.limit hb cb (hK.image (align s c).continuous) he]
    with h hh β hm x hx t y hy
  have ht := hh β hm _ (mem_image_of_mem _ hx) t ⟨y,hy⟩
  dsimp only [B] at ht
  rw [aligned_meter _ _ _ s t hc] at ht
  exact ht

/-- At fixed N the comparison holds for every compact set of Hilbert vectors,
including states whose particle number exceeds N. -/
theorem fire_fixed (N : ℕ) (p : Profile δ) (b : Slot) (C : ℝ) (hc : c ≠ 0)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ y ∈ Z, ∀ l : ℝ, |l| ≤ C →
        ‖M.fire N p b y h β t l (M.state h x) -
          M.state h (kick l (Fock.Bounded.meter N p b (epoch s c t) y) x)‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := Kick.stage_compact N p b s c a C hZ hK
  let η := ε/(|C|+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [M.probe_control,M.fixed_generator N p b hc hZ hY hη]
    with h hh hlim β hm x hx t y hy' l hl
  refine (Kick.bound (Fock.Bounded.meter N p b (epoch s c t) y) (hh N p b y β t).1
    (M.state h) x hl (ε:=η) ?_).trans_lt ?_
  · exact fun r hr => (hlim β hm _ (hy t y hy' x hx r hr) t y hy').le
  · exact (mul_lt_mul_of_pos_left ((hl.trans (le_abs_self C)).trans_lt (lt_add_one _)) hη).trans_eq
      (div_mul_cancel₀ ε (by positivity : |C| + 1 ≠ 0))

#print axioms fire_unitary
#print axioms fixed_generator
#print axioms fire_fixed

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
