import ClockFlow.PhasePath

/-! A change of eigenbasis acts on the concrete tensor-factor
projection exactly as in the orbit estimate. Small departures from
stationarity give a modulus of continuity test. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open scoped ComplexConjugate
open Static Finset Real
variable {I A B S : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]

def Basis.shift (T : Basis I A B) (w : I → ℂ) (h : ∀ i, ‖w i‖ = 1) :
    Basis I A B where
  u a b i := T.u a b i * conj (w i)
  dim := T.dim
  unit i := by simpa [h] using T.unit i
  dual a b c d := by
    rw [← T.dual a b c d]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,starRingEnd_self_apply]
    have g : w i * conj (w i) = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; simp
    linear_combination T.u a b i * conj (T.u c d i) * g

theorem Basis.rotate_v (T : Basis I A B) (x : Signs I) (p : A × A) (u : Cell I) :
    (T.shift (z x) (z_norm x)).v p u = T.v p u * char x u.1 u.2 := by
  rw [Basis.v, Basis.v, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp only [Basis.shift,map_mul,starRingEnd_apply,star_star,char]
  ring

theorem Basis.rotate_panel (T : Basis I A B) (x : Signs I) :
    (T.shift (z x) (z_norm x)).panel = rotate x T.panel := by
  funext u v
  rw [rotate, Basis.panel, Basis.panel,div_mul_eq_mul_div,sum_mul]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [T.rotate_v,T.rotate_v,map_mul,factor]
  ring

variable [DecidableEq I] [Fintype S]

def phaseChange (ρ : I → I → ℂ) (θ : I → ℝ) :=
  ∑ i, ∑ j, ‖phase (θ i-θ j)*ρ i j-ρ i j‖^2

theorem phaseChange_le (ρ : I → I → ℂ) (θ : I → ℝ) :
    phaseChange ρ θ ≤ 4*off ρ := by
  unfold off phaseChange
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with d
  · simp [d,phase]
  have h := norm_sub_le (phase (θ i-θ j)*ρ i j) (ρ i j)
  rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,one_mul] at h
  unfold phase
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem path_stability {P : Panel I} (ρ : I → I → ℂ) (hp : Spread P) (R : S → Panel I)
    {L : ℝ} (pos : 0 ≤ L)
    (localBound : ∀ θ, ∃ s, gapSq (turn P θ) (R s) ≤ L^2 * phaseChange ρ θ) :
    1 ≤ 8*Fintype.card S*L*√(off ρ) := by
  have p : 0 ≤ off ρ := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split_ifs <;> positivity
  have b : ∀ θ, ∃ s, gap (turn P θ) (R s) ≤ 2*L*√(off ρ) := by
    intro θ
    obtain ⟨s,h⟩ := localBound θ
    refine ⟨s, sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    apply h.trans
    rw [mul_pow,sq_sqrt p]
    linarith only [mul_le_mul_of_nonneg_left (phaseChange_le ρ θ) (sq_nonneg L)]
  linarith only [cover_path hp R b]

end ClockFlow.PhaseOrbit
