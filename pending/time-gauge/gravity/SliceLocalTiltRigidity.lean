import SliceLocalTiltDefect
import SliceLocalTiltProjector
import SliceConeRead

/-! # Rigidity of the projection along both normal tilts -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}
open scoped InnerProductSpace
variable {z : Jet} {f g : Frame}

theorem Acts.tilted_zero (ha : Acts F i₀ h Q B k K L) (hz : z ∈ Multi.common F)
    (hn : (F false).n z ≠ (F true).n z) (hh : h ≠ 0)
    (hp : Q z * Q z = Q z) (he : Exact F i₀ h Q k K L) (v : E) :
    tilted F Q z (coord k) v = 0 := by
  obtain ⟨m,hm⟩ := SeparatingDual.exists_separating_of_ne (R:=ℝ) hn
  let R := inclined z
  have hg : Good (Multi.chart F i₀) site R := inclined_good (f:=Multi.chart F i₀) hz
  have hj : jet R 0 = z := inclined_origin _
  have hn' : (F false).n (jet R 0) ≠ (F true).n (jet R 0) := by rwa [hj]
  have hp' : Q (jet R 0) * Q (jet R 0) = Q (jet R 0) := by rwa [hj]
  have hc := ha.tilt_defect hg hh hn' hp' m v
  have hl := he R hg m v
  dsimp only at hc hl
  rw [hl,sub_self,hj] at hc
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hc.symm).resolve_left
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh)))).resolve_left
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hm))

private def tiltMap (f : Frame) (z : Jet) : Cov →ₗ[ℝ] Jet where
  toFun := tilt f z
  map_add' := by
    intro a b
    apply Prod.ext
    · simp [tilt]
    · ext1 x
      simp [tilt,add_smul]
  map_smul' := by
    intro c a
    apply Prod.ext
    · simp [tilt]
    · ext1 x
      simp [tilt,smul_smul]

theorem normal_near (hz : z ∈ Multi.common F) (hn : (F false).n z ≠ (F true).n z) :
    ∀ᶠ w in 𝓝 z, w ∈ Multi.common F ∧ (F false).n w ≠ (F true).n w := by
  have hc := (((F false).smoothAt (hz false)).continuousAt.sub
    ((F true).smoothAt (hz true)).continuousAt)
  filter_upwards [(Multi.common_open F).eventually_mem hz,hc.eventually
    (eventually_ne_nhds (sub_ne_zero.mpr hn))] with w hw hw'
  exact ⟨hw,sub_ne_zero.mp hw'⟩

/-- Lift the three sine-pulse tests to all spatial covectors. The
idempotence hypothesis used in differentiating the projection relation
is itself a consequence of the same three tests at nearby jets. -/
theorem tilt_zero (hz : z ∈ Multi.common F) (hn : (F false).n z ≠ (F true).n z)
    (hh : h ≠ 0) (hsa : ∀ w ∈ Multi.common F, ∀ v u : E, ⟪Q w v,u⟫_ℂ = ⟪v,Q w u⟫_ℂ)
    (hexact : ∀ k : Fin 3, ∃ K L : Module.End ℂ (Dom F i₀ E),
      Acts F i₀ h Q B k K L ∧ Exact F i₀ h Q k K L)
    (i : Bool) (l : Cov) (v : E) :
    fderiv ℝ (fun w => Q w v) z (0,l.smulRight ((F i).n z)) = 0 := by
  obtain ⟨_,_,ha,_⟩ := hexact 0
  have hq (x : E) : DifferentiableAt ℝ (fun w => Q w x) z :=
    (ha.smooth_weight hz (.inr hn) hh x).differentiableAt (by simp)
  have hp := (normal_near hz hn).mono fun w hw =>
    And.intro (projective_auto hw.1 (.inr hw.2) hh hexact) (hsa w hw.1)
  have hc (k : Fin 3) : velocity Q (F i) z (coord k) v = 0 := by
    obtain ⟨_,_,hk,he⟩ := hexact k
    exact separate_tilt hq hp (hk.tilted_zero hz hn hh hp.self_of_nhds.1 he) i v
  change fderiv ℝ (fun w => Q w v) z (tiltMap (F i) z l) = 0
  rw [Cone.expand l,map_sum,map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul,map_smul]
  exact smul_eq_zero_of_right _ (hc k)

theorem tilt_zero_sa [CompleteSpace E]
    (hz : z ∈ Multi.common F) (hn : (F false).n z ≠ (F true).n z)
    (hh : h ≠ 0) (hsa : ∀ w ∈ Multi.common F, IsSelfAdjoint (Q w))
    (hexact : ∀ k : Fin 3, ∃ K L : Module.End ℂ (Dom F i₀ E),
      Acts F i₀ h Q B k K L ∧ Exact F i₀ h Q k K L)
    (i : Bool) (l : Cov) (v : E) :
    fderiv ℝ (fun w => Q w v) z (0,l.smulRight ((F i).n z)) = 0 :=
  tilt_zero hz hn hh (fun w hw x y => (hsa w hw).isSymmetric x y) hexact i l v

#print axioms Acts.tilted_zero
#print axioms tilt_zero
#print axioms tilt_zero_sa
end ADM.Slice.Local.Slope
