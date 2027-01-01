import TorusShearVacGrowth
import TorusQuantumDistance

/-! # Physical shear detectors and divergent speed at fixed spatial cutoff -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open TorusQuantum (kernel shearQ shearP wavePhase radial)
open ScaleTT (Frame)
variable {S : Finset Site} {c s r x y : ℝ}

variable (b : Frame) (ρ : Width)

variable (hc : c ≠ 0)

open TorusQuantum (model chartAt momentum momentum_zero momentum_hom)
open ScaleQuantum (ket probability)
variable (S : Finset Site) (r : ℝ)

@[simp] theorem particles_card (n : ℕ) : (particles S n).card = n :=
  Multiset.card_replicate _ _

@[simp] theorem particles_momentum (n : ℕ) : momentum (particles S n) = 0 := by
  induction n with
  | zero => exact momentum_zero
  | succ n ih =>
    change momentum (Sum.inl 0 ::ₘ particles S n) = 0
    rw [momentum_hom,ih]

theorem particles_ne {n : ℕ} (hn : 0 < n) : particles S n ≠ 0 := by
  intro e
  have h := particles_card S n
  rw [e,Multiset.card_zero] at h
  exact hn.ne h

def response (n : ℕ) : ℝ := ((-4/c) / b.unit^2)^2 * ‖amplitude b ρ hc S r n‖^2

def state {n N : ℕ} (hn : n ≤ N) : (model b ρ hc S).Basis N :=
  ⟨particles S n,((model b ρ hc S).mem_support N _).mpr
    ⟨(particles_card S n).le.trans hn,particles_momentum S n⟩⟩

theorem state_ne {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    state b ρ hc S hN ≠ (model b ρ hc S).vacuum N :=
  fun e => particles_ne S hn (congrArg Subtype.val e)

theorem response_actual {n N : ℕ} (hN : n ≤ N) :
    (model b ρ hc S).response r (state b ρ hc S hN) = response b ρ hc S r n := rfl

theorem response_limit {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    Tendsto (fun t => probability (state b ρ hc S hN) ((model b ρ hc S).launch N r t) /
      (t-r)^2) (𝓝[≠] r) (𝓝 (response b ρ hc S r n)) :=
  (model b ρ hc S).probability_limit r _ (state_ne b ρ hc S hn hN)

theorem response_large (B : ℝ) : ∃ᶠ n in atTop, B < response b ρ hc S r n := by
  let a := ((-4/c) / b.unit^2)^2
  have ha : 0 < a := sq_pos_of_ne_zero (model b ρ hc S).moving
  apply (superexponential b ρ hc S r (Real.sqrt (|B| / a)) (A:=1) one_pos).mono
  intro n hn
  rw [one_pow,mul_one] at hn
  have ht := pow_lt_pow_left₀ hn (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (by positivity),div_lt_iff₀' ha] at ht
  exact (le_abs_self _).trans_lt ht

theorem detector (B : ℝ) :
    ∃ n : ℕ, 0 < n ∧ B < response b ρ hc S r n ∧ ∀ N (hN : n ≤ N),
      (model b ρ hc S).Reads r (state b ρ hc S hN) := by
  obtain ⟨n,hb,hn⟩ := ((response_large b ρ hc S r (max B 0)).and_eventually
    (eventually_gt_atTop 0)).exists
  refine ⟨n,hn,(le_max_left _ _).trans_lt hb,?_⟩
  intro N hN
  have he : amplitude b ρ hc S r n ≠ 0 := by
    intro h
    have hp := (le_max_right _ _).trans_lt hb
    simp [response,h] at hp
  obtain ⟨p,hp,_,hr,_⟩ := (model b ρ hc S).detects (n:=N) ((particles_card S n).le.trans hN)
    (particles_ne S hn) (r:=r) he
  have hq : p = state b ρ hc S hN := Subtype.ext hp
  exact hq ▸ hr

/-- A fixed spatial regulator suffices. Any cutoff-dependent choice of
a parallel component, including the global phase velocity, is allowed. -/
theorem divergent_speed (a : ℕ → ℂ) :
    Tendsto (fun N => ‖(model b ρ hc S).velocity N r +
      a N • ket ((model b ρ hc S).vacuum N)‖^2) atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  obtain ⟨n,hn,hb,_⟩ := detector b ρ hc S r B
  filter_upwards [eventually_ge_atTop n] with N hN
  exact hb.le.trans ((model b ρ hc S).shifted_response_le _ (state_ne b ρ hc S hn hN) r (a N))

#print axioms response_limit
#print axioms detector
#print axioms divergent_speed

end ADM.Quantum.TorusShearVac
