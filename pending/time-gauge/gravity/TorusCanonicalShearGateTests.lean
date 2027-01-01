import TorusCanonicalShearGatePair
import SliceKickPhase
import TorusOrbitEnergyFixed

/-! # The shear and TT marginals of an instrumented launch -/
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

open MeasureTheory
open AntiWick.Infinite (component operator diagonal diagonal_integrable analyze law
  vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized Controls)
open ADM.Slice.Kick (pulse pulse_norm pulse_inner pulse_unitary pulse_eq_kick pulse_localized
  label_start start)
variable {s c a T ε p h : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width}

theorem pulse_comm (i : Site) (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) :
    Commute (S i) (pulse a ρ j h p) ∧ Commute (Z i) (pulse a ρ j h p) := by
  rw [pulse_eq_kick]
  exact ⟨ADM.Slice.kick_intertwine _ (commutes i a ρ j h).1.eq,
    ADM.Slice.kick_intertwine _ (commutes i a ρ j h).2.eq⟩

theorem shear_comm (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ)
    (B : Detector) (hg : ∀ z w, B.value (Function.update z (.inl j) w) = B.value z) :
    Commute (Readout.meter a ρ j h) B.act := by
  let A := (Readout.detector a ρ j).dilate (Real.sqrt h)
  have e : Commute A.op B.op := by
    apply SlotAlgebra.commute (fun k => Sum.inl j ≠ k)
    · intro k hk n m
      refine Fluct.E_commutes (C:=A.toProbe) ?_ n m
      intro z b
      change TorusAtlas.Clip.single 1 ((a⁻¹ • shearX ρ)
        (Real.sqrt h • Function.update z k b (.inl j))) = _
      rw [Function.update_of_ne hk]
      rfl
    · intro k hk n m
      obtain rfl := not_not.mp hk
      exact Fluct.E_commutes (C:=B.toProbe) hg n m
  change Readout.meter a ρ j h * B.act = _
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun e.eq x.val

/-- A box test covers one finite block of coordinates. -/
def box (J : Finset AllMode) (α : Labels) (d : AllMode → ℝ) : Set Labels :=
  {y | ∀ k ∈ J, dist (y k) (α k) < d k}

theorem box_open (J : Finset AllMode) (α : Labels) (d : AllMode → ℝ) :
    IsOpen (box J α d) := by
  rw [show box J α d = ⋂ k ∈ J, {z : Labels | dist (z k) (α k) < d k} by
    ext z; simp [box]]
  exact isOpen_biInter_finset fun k _ => isOpen_lt
    ((continuous_apply k).dist continuous_const) continuous_const

theorem box_mem (J : Finset AllMode) (α : Labels) {d : AllMode → ℝ} (hd : ∀ k, 0 < d k) :
    box J α d ∈ 𝓝 α :=
  (box_open J α d).mem_nhds (fun k _ => by simpa using hd k)

open scoped Classical in
def miss (J : Finset AllMode) (α : Labels) (hα : ∀ i : Site, ∀ b : Bool, α (.inr (i,b)) = 0)
    (d : AllMode → ℝ) (h : ℝ) : Detector where
  value z := if Real.sqrt h • z ∈ box J α d then 0 else 1
  measurable := Measurable.ite ((box_open J α d).measurableSet.preimage
    (measurable_const.smul measurable_id)) measurable_const measurable_const
  cap := 1
  bounded z := by split <;> norm_num
  invariant l := by
    intro t z
    have e (k : AllMode) :
        dist ((Real.sqrt h • AntiWick.turn (AntiWick.Infinite.component l) t z) k) (α k) =
        dist ((Real.sqrt h • z) k) (α k) := by
      rcases k with k|⟨i,b⟩
      · simp [AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component]
      · simp [hα,AntiWick.turn,Bargmann.phase_norm]
    simp only [box,mem_setOf_eq,e]
    split <;> rfl

theorem miss_ignores (J : Finset AllMode) (α : Labels) (hα) (d : AllMode → ℝ)
    (h : ℝ) {k : AllMode} (hk : k ∉ J) (z : Labels) (b : ℂ) :
    (miss J α hα d h).value (Function.update z k b) = (miss J α hα d h).value z := by
  have e : Real.sqrt h • Function.update z k b ∈ box J α d ↔ Real.sqrt h • z ∈ box J α d := by
    apply forall_congr'
    intro l
    apply forall_congr'
    intro hl
    have he : l ≠ k := by rintro rfl; exact hk hl
    rw [Pi.smul_apply,Function.update_of_ne he,Pi.smul_apply]
  simp only [miss]
  split <;> split <;> first | rfl | tauto

theorem miss_good {J : Finset AllMode} {α : Labels} (hα) {d : AllMode → ℝ}
    {η : ℝ} {x : ↥neutral} (hc : Controls (box J α d) h η x) :
    (⟪x,(miss J α hα d h).act x⟫_ℂ).re ≤ η := by
  let A := miss J α hα d h
  exact hc A.value A.measurable A.bounded A.invariant
    (fun z => by simp only [A,miss];split <;> norm_num)
    (fun z hz => by simp only [A,miss,if_pos hz])

#print axioms pulse_comm
#print axioms shear_comm
#print axioms miss_good
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
