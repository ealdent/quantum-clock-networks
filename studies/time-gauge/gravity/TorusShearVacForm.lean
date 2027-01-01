import TorusShearVacTangent
import TorusForm

/-! # Failure of particle-weighted form estimates at fixed spatial cutoff -/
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

open TorusForm (Block vac neutral_mem energy column H_hermitian sq read mass aligned_unit
  after_diagonal expectation intensity)

def level {n N : ℕ} (h : n ≤ N) : Block S N :=
  ⟨particles S n,(neutral_mem _).mpr ⟨(particles_card _ _).le.trans h,particles_momentum _ _⟩⟩

theorem level_ne {n N : ℕ} (hn : 0 < n) (h : n ≤ N) : level S h ≠ vac S N :=
  fun e => particles_ne _ hn (congrArg Subtype.val e)

theorem energy_level (n : ℕ) : energy (particles S n) = 1 := by
  induction n with
  | zero => exact TorusForm.energy_zero
  | succ n ih =>
    change energy (Sum.inl 0 ::ₘ particles S n) = 1
    rw [energy,Multiset.map_cons,Multiset.sum_cons,
      show TorusForm.freq (S:=S) (Sum.inl 0) = 0 from rfl,zero_add]
    exact ih

/-- The only growth condition is on the single occupied shear. It is
imposed on the weighted norm of the basis vector, uniformly in N. -/
structure Controlled (W : ∀ N : ℕ, Block S N → ℝ) : Prop where
  pos : ∀ N i, 0 < W N i
  vacuum : ∀ N, W N (vac S N) = 1
  bound : ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n N (h : n ≤ N), Real.sqrt (W N (level S h)) ≤ C * A^n

variable (W : ∀ N : ℕ, Block S N → ℝ) (hw : Controlled S W)
include hw

theorem shear_unit (B : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∀ N (h : n ≤ N), ∃ x : Block S N → ℂ, sq (W N) x = 1 ∧
      (∀ i, i ≠ level S h → x i = 0) ∧ B < (read (column b ρ hc r) x).re := by
  classical
  obtain ⟨C,A,_,hA,h⟩ := hw.bound
  obtain ⟨n,ha,hn⟩ := ((superexponential b ρ hc S r (|B| * C) hA).and_eventually
    (eventually_gt_atTop 0)).exists
  refine ⟨n,hn,fun N hN => ?_⟩
  let i := level S hN
  have hv : |B| * Real.sqrt (W N i) < ‖column b ρ hc r i‖ :=
    (mul_le_mul_of_nonneg_left (h n N hN) (abs_nonneg _)).trans_lt (by rw [← mul_assoc]; exact ha)
  have hm : B^2 < mass (W N) (column b ρ hc r) {i} := by
    rw [mass,Finset.sum_singleton,lt_div_iff₀ (hw.pos _ _)]
    have he := pow_lt_pow_left₀ hv (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow,sq_abs,Real.sq_sqrt (hw.pos _ _).le] at he
    exact he
  obtain ⟨x,hx,hs,hr⟩ := aligned_unit _ _ _ (hw.pos N) ((sq_nonneg _).trans_lt hm)
  refine ⟨x,hs,fun j hj => hx j (by simpa only [Finset.mem_singleton] using hj),?_⟩
  rw [hr,Complex.ofReal_re]
  exact (le_abs_self B).trans_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hm)

theorem form_escape (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ offset : (Block S N → ℝ) → ℝ, ∃ y : Block S N → ℂ,
      sq (W N) y = 1 ∧ B < |expectation (TorusForm.H b ρ hc r S N) y - offset (intensity y)| := by
  obtain ⟨n,hn,h⟩ := shear_unit b ρ hc S r W hw B
  filter_upwards [eventually_ge_atTop n] with N hN
  intro offset
  obtain ⟨x,hx,hs,hr⟩ := h N hN
  have hv := hs _ (level_ne S hn hN).symm
  exact after_diagonal (TorusForm.H b ρ hc r S N) (H_hermitian b ρ hc r)
    (hw.vacuum N) hv hx hr offset

#print axioms energy_level
#print axioms shear_unit
#print axioms form_escape

end ADM.Quantum.TorusShearVac
