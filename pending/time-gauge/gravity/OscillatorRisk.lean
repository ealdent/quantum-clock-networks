import OscillatorBatch

/-! # Finite mean-square and failure bounds for cyclic time coordinates -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


namespace Readout

def inside (x : ℝ) : Prop := x ∈ Set.Icc (0:ℝ) 1

theorem reading_inside (x : ℝ) : inside (reading x) := by
  unfold inside reading
  constructor <;> linarith [Real.neg_one_le_sin x,Real.sin_le_one x]

/-- Joint law of the two counts. Only the within-setting Bernoulli
marginals are prescribed. The two batches may be correlated. -/
structure Trials (n : ℕ) (p q : ℝ) where
  mean : ((ℝ × ℝ) → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ {F G : (ℝ × ℝ) → ℝ}, (∀ k, F k ≤ G k) → mean F ≤ mean G
  first : ∀ F, mean (fun k => F k.1) = count p n F
  second : ∀ F, mean (fun k => F k.2) = count q n F

def independent (n : ℕ) {p q : ℝ} (hp : inside p) (hq : inside q) : Trials n p q where
  mean :=
    { toFun := fun F => count p n (fun k => count q n (fun l => F (k,l)))
      map_add' := by
        intro F G
        change count p n (fun k => count q n ((fun l => F (k,l)) + (fun l => G (k,l)))) = _
        simp only [map_add]
        exact map_add (count p n) _ _
      map_smul' := by
        intro a F
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
        simp_rw [count_scale] }
  mono e := count_mono hp n (fun k => count_mono hq n (fun l => e (k,l)))
  first F := by
    change count p n (fun k => count q n (fun _ => F k)) = _
    simp_rw [count_const]
  second F := count_const p n (count q n F)

def phasePoint (m τ : ℝ) := (Real.sin (m*τ), Real.cos (m*τ))
def estimate (n : ℕ) (k : ℝ × ℝ) := (decode (k.1/n),decode (k.2/n))
def errorSq (x y : ℝ × ℝ) := (x.1-y.1)^2 + (x.2-y.2)^2

theorem alias_error (m τ t : ℝ) :
    errorSq (phasePoint m τ) (phasePoint m t) = 2 - 2*Real.cos (m*(τ-t)) := by
  rw [mul_sub,Real.cos_sub]
  simp only [errorSq,phasePoint]
  linear_combination Real.sin_sq_add_cos_sq (m*τ) + Real.sin_sq_add_cos_sq (m*t)

variable {m τ : ℝ} {n : ℕ}

def design (m τ : ℝ) (n : ℕ) :
    Trials n (readPair m τ).1 (readPair m τ).2 :=
  independent n (reading_inside _) (reading_inside _)

theorem risk (hn : 0 < n) (T : Trials n (readPair m τ).1 (readPair m τ).2) :
    T.mean (fun k => errorSq (estimate n k) (phasePoint m τ)) ≤ 8/n := by
  let F (k : ℝ) := (decode (k/n)-Real.sin (m*τ))^2
  let G (k : ℝ) := (decode (k/n)-Real.cos (m*τ))^2
  change T.mean ((fun k => F k.1)+(fun k => G k.2)) ≤ _
  rw [map_add,T.first F,T.second G]
  refine (add_le_add (one_risk (Real.abs_sin_le_one _) hn)
      (one_risk (Real.abs_cos_le_one _) hn)).trans_eq ?_
  ring

def miss (n : ℕ) (m τ ε : ℝ) (k : ℝ × ℝ) : ℝ :=
  if ε^2 ≤ errorSq (estimate n k) (phasePoint m τ) then 1 else 0

theorem failure (hn : 0 < n) (T : Trials n (readPair m τ).1 (readPair m τ).2)
    {ε : ℝ} (he : 0 < ε) :
    T.mean (miss n m τ ε) ≤ 8/(n*ε^2) := by
  have h : T.mean ((ε^2) • miss n m τ ε) ≤
      T.mean (fun k => errorSq (estimate n k) (phasePoint m τ)) := by
    apply T.mono
    intro k
    rw [Pi.smul_apply,smul_eq_mul,miss]
    split
    · rwa [mul_one]
    · rw [mul_zero,errorSq]
      positivity
  rw [map_smul,smul_eq_mul] at h
  rw [←div_div,le_div_iff₀ (sq_pos_of_pos he),mul_comm]
  exact h.trans (risk hn T)

#print axioms design
#print axioms alias_error
#print axioms risk
#print axioms failure
end Readout
end ADM.Quantum.HalfFock.Oscillator
