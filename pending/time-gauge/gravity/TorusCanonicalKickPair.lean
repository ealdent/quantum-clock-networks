import TorusCanonicalKickSchedule

/-! # Ordered products of two actual pulses on one physical preparation -/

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

/-- Compact range of one unrestricted free pulse. -/
theorem free_step (p : Profile δ) (b : Slot) (s c a C : ℝ) (hZ : IsCompact Z) (hK : IsCompact K) :
    ∃ Y : Set Fock.Space, IsCompact Y ∧
      ∀ x ∈ K, ∀ t : Reading a, ∀ z ∈ Z, ∀ l : ℝ, |l| ≤ C →
        Fock.Pulse.localUnitary p b l (epoch s c t) z x ∈ Y := by
  have he := (isCompact_Icc (a:= -a) (b:=a)).image (Kick.epoch_continuous s c)
  have hy := ((isCompact_Icc (a:= -C) (b:=C)).prod (he.prod (hZ.prod hK))).image
    (Fock.Pulse.localUnitary_joint p b)
  refine ⟨_,hy,fun x hx t z hz l hl => ?_⟩
  exact ⟨(l,epoch s c t,z,x),⟨abs_le.mp hl,mem_image_of_mem _ (abs_le.mp t.property),hz,hx⟩,rfl⟩

theorem append_bound {N : ℕ} {p : Profile δ} {b : Slot} {y : X}
    {h : ℝ} {β : ScaleTT.Frame} {t : Reading a} (hsa : IsSelfAdjoint (M.probe N p b y h β t))
    (l : ℝ) (x : ↥neutral) (v : Fock.Space) :
    ‖M.fire N p b y h β t l x - M.state h (Fock.Pulse.localUnitary p b l (epoch s c t) y v)‖ ≤
      ‖x - M.state h v‖ + M.fireGap N p b y h β t l v := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (M.fire N p b y h β t l (M.state h v)) _).trans ?_
  rw [← map_sub]
  exact add_le_add (kick_norm l hsa (x - M.state h v)).le le_rfl

variable {M} {N N' : ℝ → ℕ} {p : Profile δ} {q : Profile σ} {b d : Slot}

/-- The right-hand pulse acts first. Both strengths and positions vary independently. -/
theorem Fires.two (hp : M.Fires p b N) (hq : M.Fires q d N') (C : ℝ)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t : Reading a, ∀ y ∈ Z, ∀ z ∈ Z, ∀ l m : ℝ, |l| ≤ C → |m| ≤ C →
        ‖(M.fire (N h) p b y h β r l * M.fire (N' h) q d z h β t m) (M.state h x) -
          M.state h ((Fock.Pulse.localUnitary p b l (epoch s c r) y *
            Fock.Pulse.localUnitary q d m (epoch s c t) z) x)‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := free_step q d s c a C hZ hK
  filter_upwards [M.probe_control,hp C hZ hY (half_pos he),hq C hZ hK (half_pos he)]
    with h hsa ha hb β hm x hx r t y hyy z hz l m hl hM
  exact (M.append_bound (hsa (N h) p b y β r).1 l
    (M.fire (N' h) q d z h β t m (M.state h x))
    (Fock.Pulse.localUnitary q d m (epoch s c t) z x)).trans_lt
      ((add_lt_add (hb β hm x hx t z hz m hM)
        (ha β hm _ (hy x hx t z hz m hM) r y hyy l hl)).trans_eq (add_halves _))

#print axioms free_step
#print axioms append_bound
#print axioms Fires.two

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
