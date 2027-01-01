import TorusSharpMeters
import TorusSharpCriterion
import TorusSharpDomain

/-! # The physical operator domain is exactly the domain of bounded spectral recovery -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}

variable {L : Op D} {A : Detector} {ha : 0 < a} {d : ℝ} {x y : ↥neutral}

/-- A graph in the physical units of the chart. -/
def Scaled (L : Op D) (d : ℝ) (x y : ↥neutral) : Prop :=
  (x,(d:ℂ)⁻¹ • y) ∈ graph L

theorem scaled_iff (hd : d ≠ 0) :
    Scaled L d x y ↔ ∃ u, (x,u) ∈ graph L ∧ y = (d:ℂ) • u := by
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  constructor
  · exact fun hv => ⟨_,hv,(smul_inv_smul₀ hn _).symm⟩
  · rintro ⟨z,hz,rfl⟩
    rwa [Scaled,inv_smul_smul₀ hn]

theorem Scaled.unique (hs : NormalField.Sym j L) (hd : d ≠ 0)
    (hx : Scaled L d x y) {z : ↥neutral} (hz : Scaled L d x z) : y = z := by
  obtain ⟨u,hu,rfl⟩ := (scaled_iff hd).mp hx
  obtain ⟨v,hv,rfl⟩ := (scaled_iff hd).mp hz
  rw [graph_unique hs hu hv]

def sensor (ha : 0 < a) (hk : 0 < k) (A : Detector) (n : ℕ) :=
  (Complex.ofReal (k/2)) • decoded ha hk A n

theorem sensor_self (ha : 0 < a) (hk : 0 < k) (A : Detector) (n : ℕ) :
    IsSelfAdjoint (sensor ha hk A n) :=
  IsSelfAdjoint.smul (show IsSelfAdjoint (Complex.ofReal (k/2)) by simp [IsSelfAdjoint])
    (decoded_self ha hk A n)

/-- Determine both the domain and the value from one sequence of bounded operators.
Outside the domain every fixed norm threshold is eventually exceeded. -/
structure Recovers (L : Op D) (d : ℝ) (S : ℕ → ↥neutral →L[ℂ] ↥neutral) : Prop where
  symmetric : ∀ n, IsSelfAdjoint (S n)
  limit : ∀ x y, Scaled L d x y ↔ Tendsto (fun n => S n x) atTop (𝓝 y)
  finite : ∀ x, (∃ y, (x,y) ∈ graph L) ↔ ∃ M : ℝ, ∀ n, ‖S n x‖ ≤ M
  outside : ∀ x, (¬∃ y, (x,y) ∈ graph L) → Tendsto (fun n => ‖S n x‖) atTop atTop

theorem Reading.recovers (R : Reading ha k i A L b) (hk : 0 < k) (hb : b ≠ 0)
    (hm : Maximal L) (hd : k/2*b = d) :
    Recovers L d (sensor ha hk A) := by
  subst d
  have hn : (k/2:ℝ) ≠ 0 := (half_pos hk).ne'
  have hn' : Complex.ofReal (k/2) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hl := graph_iff_tendsto hb hm (decoded_self ha hk A) (R.on_core hk) (R.compare hk)
  have hf := domain_iff_bounded hb hm (decoded_self ha hk A) (R.on_core hk) (R.compare hk)
  have hm' (x : ↥neutral) (n : ℕ) :
      ‖sensor ha hk A n x‖ = (k/2)*‖decoded ha hk A n x‖ := by
    rw [sensor,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (half_pos hk)]
  refine ⟨sensor_self _ _ _,?_,?_,?_⟩
  · intro x y
    rw [scaled_iff (mul_ne_zero hn hb)]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rw [Complex.ofReal_mul,mul_smul]
      exact ((hl x u).mp hu).const_smul _
    · intro ht
      have hd : (b:ℂ) ≠ 0 := by exact_mod_cast hb
      refine ⟨(b:ℂ)⁻¹ • (Complex.ofReal (k/2))⁻¹ • y,(hl x _).mpr ?_,?_⟩
      · rw [smul_inv_smul₀ hd]
        simpa only [sensor,ContinuousLinearMap.smul_apply,inv_smul_smul₀ hn'] using
          ht.const_smul (Complex.ofReal (k/2))⁻¹
      · rw [Complex.ofReal_mul,mul_smul,smul_inv_smul₀ hd,smul_inv_smul₀ hn']
  · intro x
    rw [hf x]
    constructor
    · rintro ⟨M,hM⟩
      exact ⟨k/2*M,fun n => by
        rw [hm']
        exact mul_le_mul_of_nonneg_left (hM n) (half_pos hk).le⟩
    · rintro ⟨M,hM⟩
      refine ⟨M/(k/2),fun n => (le_div_iff₀ (half_pos hk)).mpr ?_⟩
      rw [mul_comm,← hm']
      exact hM n
  · intro x hout
    simp_rw [hm']
    exact (norm_atTop_of_not_domain hb hm (decoded_self ha hk A) (R.on_core hk) hout
      ).const_mul_atTop (half_pos hk)

variable (ha : 0 < a) (ρ : TorusQuantum.Width) (hh : 0 < h) (i : Fin 5)

def sensorQ := sensor ha (scale_pos ρ hh) (meterQ ha ρ h i)
def sensorP := sensor ha (momentum_pos ρ hh) (meterP ha ρ h i)

theorem recover_Q :
    Recovers (Q i) (positionScale ρ h) (sensorQ ha ρ hh i) :=
  (readingQ ha ρ h i).recovers (scale_pos ρ hh) (by norm_num) (Q_maximal i) (by ring)

theorem recover_P :
    Recovers (P h i) (positionScale ρ h)⁻¹ (sensorP ha ρ hh i) := by
  refine (readingP ha ρ h i hh).recovers (momentum_pos ρ hh) (inv_ne_zero hh.ne')
    (P_maximal h i) ?_
  have hn := (scale_pos ρ hh).ne'
  have hp := scale_pair ρ hh
  field_simp
  nlinarith only [hp]

#print axioms scaled_iff
#print axioms Scaled.unique
#print axioms sensor_self
#print axioms Reading.recovers
#print axioms recover_Q
#print axioms recover_P

end ADM.Quantum.Sharp.Free
