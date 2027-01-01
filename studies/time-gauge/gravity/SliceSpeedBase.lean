import SliceTravel
import TorusOrbitBoundRates2

/-! # Strong Heisenberg rate correspondence for physical detector symbols -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology
open Quantum
open Quantum.TorusAtlas (Atlas Gauge shearUnit)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (reading signal initialSpeed field field_smooth)
open Quantum.Motion (Launch WaveBounds label)
open Quantum.Motion.Readout (detector meter pointer speed speed_pos)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral physical_norm embed)
open Quantum.AntiWick.Infinite.Packet (Labels Localized)
open Quantum.AntiWick.Infinite.Packet.Chart (quantum_hbar)
open Quantum.Osgood (Detector Barrier Track Probe BddTwo UniformZero classicalRate
  classicalRate_bound fullBracket fullBracket_joint physical_bracket unitFrame packetState
  packetState_norm atPlanck atPlanck_pos atPlanck_width atPlanck_limit clockK clockU bracket
  shearProbe_smooth shearDetector_lifts shearX)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {s c a T ε δ p r t h : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

variable {D C : ℝ} {F : ℝ → Detector} {α : ℝ → Labels}
  {R : Finset LatticeCharge.Site} {B : Detector} {H : Probe (TorusQuantum.Mode R)}

/-- The physical clock bracket in the actual dilation convention. -/
def instant (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (B : Detector) (h t : ℝ) :=
  let b := atPlanck β h
  bracket b.hbar (clockK b ρ w t).act (B.dilate b.unit).act

theorem velocity_instant (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (B : Detector) (hh : 0 < h) (t : ℝ) :
    velocity (path β ρ w h) h (B.dilate (Real.sqrt h)).act t =
      view (path β ρ w h) h (instant β ρ w B h t) t := by
  have hu : (atPlanck β h).unit = Real.sqrt h := by rw [atPlanck_pos β hh]; rfl
  have hh' : (atPlanck β h).hbar = h := by rw [atPlanck_pos β hh,quantum_hbar]
  simp only [velocity,view,instant,bracket,hh',hu,div_eq_mul_inv,Complex.ofReal_inv,
    mul_smul_comm,smul_mul_assoc]
  rfl

/-- One rate bound for the entire time line and all h in (0,1]. -/
theorem rate_upper (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hg : BddTwo H) (hl : B.Lifts (embed R) H) :
    ∃ M : ℝ, 0 < M ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ t : ℝ,
      ‖velocity (path β ρ w h) h (B.dilate (Real.sqrt h)).act t‖ ≤ M := by
  obtain ⟨A,hA⟩ := physical_bracket β ρ w hg hl
  let C := (classicalRate β ρ w hg hl 0).cap
  refine ⟨|A| + |C| + 1,by positivity,fun h hh hh' t => ?_⟩
  let Z := (classicalRate β ρ w hg hl t).dilate (atPlanck β h).unit
  have hz : ‖Z.act‖ ≤ C := physical_norm _ _ Z.bounded Z.invariant
  have he : ‖instant β ρ w B h t - Z.act‖ ≤ A * (atPlanck β h).hbar :=
    hA _ (atPlanck_width β h) t
  rw [atPlanck_pos β hh,quantum_hbar] at he
  rw [velocity_instant _ _ _ _ hh,view_norm]
  refine (norm_le_norm_sub_add _ Z.act).trans ?_
  exact (add_le_add (he.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hh.le).trans
    (mul_le_of_le_one_right (abs_nonneg _) hh'))) (hz.trans (le_abs_self _))).trans
    (le_add_of_nonneg_right zero_le_one)

/-- Strong convergence on each localized input, uniformly over the full
closed observation segment. Joint continuity suffices for the rate symbol. -/
theorem rate_strong (e : Barrier T D C β ρ w F)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    (hg : BddTwo H) (hl : B.Lifts (embed R) H) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ‖velocity (path β ρ w h) h (B.dilate (Real.sqrt h)).act t (ψ h) -
        (fullBracket (unitFrame β) ρ w t hg (α t) : ℂ) • ψ h‖) := by
  have hi := e.packet_initial q.time hp q.initial
  have hn : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖ψ h‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hp.unit h hh).le
  obtain ⟨M,hM⟩ := classicalRate_bound β ρ w hg hl
  have hR := q.joint (U:=classicalRate β ρ w hg hl)
    (fullBracket_joint (unitFrame β) ρ w hg) hM
  have hr := e.readout hR q.time (atPlanck_width β) (atPlanck_limit β) hn hi
  obtain ⟨A,hA⟩ := physical_bracket β ρ w hg hl
  have ha := (atPlanck_limit β).const_mul A
  rw [mul_zero] at ha
  intro δ hδ
  have hδ' := half_pos hδ
  filter_upwards [self_mem_nhdsWithin,hr _ hδ',ha.eventually (gt_mem_nhds hδ')]
    with h hh he hA' t ht
  have hh' : 0 < h := hh
  specialize he t ht
  rw [← (clockU (atPlanck β h) ρ w t).norm_map,map_sub,map_smul,
    LinearIsometryEquiv.apply_symm_apply,abs_of_nonneg (norm_nonneg _)] at he
  rw [abs_of_nonneg (norm_nonneg _),velocity_instant _ _ _ _ hh',view_error,
    U_eq_packet β ρ w hh' ψ t]
  let Z := (classicalRate β ρ w hg hl t).dilate (atPlanck β h).unit
  have hb := (instant β ρ w B h t - Z.act).le_of_opNorm_le
    (hA _ (atPlanck_width β h) t) (packetState β ρ w ψ h t)
  rw [ContinuousLinearMap.sub_apply,packetState_norm hp hh',mul_one] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Z.act (packetState β ρ w ψ h t)) _).trans_lt
    ((add_lt_add (hb.trans_lt hA') he).trans_eq (add_halves δ))

#print axioms velocity_instant
#print axioms rate_upper
#print axioms rate_strong

end ADM.Slice
