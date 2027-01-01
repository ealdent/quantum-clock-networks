import OscillatorDecode

/-! # Finite independent repetitions of each coherent binary readout

The recursion integrates out the last Bernoulli result. The operator
therefore acts on functions of the total count, not the whole bit string.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


namespace Readout

def step (p : ℝ) : Module.End ℝ (ℝ → ℝ) where
  toFun F x := (1-p)*F x + p*F (x+1)
  map_add' F G := by funext x; simp only [Pi.add_apply]; ring
  map_smul' a F := by funext x; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]; ring

def count (p : ℝ) : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ
  | 0 => LinearMap.proj 0
  | n+1 => (count p n).comp (step p)

theorem count_step (p : ℝ) (n : ℕ) (F : ℝ → ℝ) :
    count p (n+1) F = count p n (fun x => (1-p)*F x + p*F (x+1)) := rfl

theorem count_const (p : ℝ) (n : ℕ) (a : ℝ) : count p n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count_step,show (1-p)*a+p*a=a by ring,ih]

theorem count_mono {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    {F G : ℝ → ℝ} (he : ∀ x, F x ≤ G x) : count p n F ≤ count p n G := by
  induction n generalizing F G with
  | zero => exact he 0
  | succ n ih =>
    rw [count_step,count_step]
    exact ih fun x => add_le_add (mul_le_mul_of_nonneg_left (he x) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (he _) hp.1)

theorem count_shift (p : ℝ) (n : ℕ) (F : ℝ → ℝ) (a : ℝ) :
    count p n (fun x => F x + a) = count p n F + a := by
  simpa only [count_const] using map_add (count p n) F (fun _ => a)

theorem count_scale (p : ℝ) (n : ℕ) (F : ℝ → ℝ) (a : ℝ) :
    count p n (fun x => a * F x) = a * count p n F :=
  map_smul (count p n) a F

theorem count_square (p : ℝ) (n : ℕ) :
    count p n (fun x => (x-n*p)^2) = n*(p*(1-p)) := by
  induction n with
  | zero => change ((0:ℝ)-(↑(0:ℕ))*p)^2 = _; simp
  | succ n ih =>
    have e (x : ℝ) : (1-p)*(x-(↑(n+1:ℕ))*p)^2 + p*(x+1-(↑(n+1:ℕ))*p)^2 =
        (x-n*p)^2 + p*(1-p) := by push_cast; ring
    rw [count_step]
    simp_rw [e]
    rw [count_shift,ih,Nat.cast_succ]
    ring

theorem one_risk {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    count (reading x) n (fun k => (decode (k/n)-x)^2) ≤ 4/n := by
  let p := reading x
  have h : p ∈ Set.Icc (0:ℝ) 1 := by
    unfold p reading
    constructor <;> linarith [Real.neg_one_le_sin x,Real.sin_le_one x]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he (k : ℝ) : (decode (k/n)-x)^2 ≤ (16/(n:ℝ)^2) * (k-n*p)^2 := by
    refine (decode_sq (k/n) hx).trans_eq ?_
    dsimp [p]
    field_simp
  refine (count_mono h n he).trans ?_
  rw [count_scale,count_square]
  field_simp
  nlinarith [sq_nonneg (2*p-1)]

#print axioms count_square
#print axioms one_risk
end Readout
end ADM.Quantum.HalfFock.Oscillator
