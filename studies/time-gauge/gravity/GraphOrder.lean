import ADMVolume

/-! # Extracting a highest spatial derivative on the torus

For an operator T on scalar variations set
δT(r) = cos(x⁰) T(sin(x⁰) r) − sin(x⁰) T(cos(x⁰) r).
This vanishes on multiplication. Each iteration lowers differential
order by one, and δⁿ(∂₀ⁿ) = n! id globally, without a coordinate patch.
-/
noncomputable section
namespace ADM.Quantum.ContactOrder
open TorusSpace Wheeler
set_option maxHeartbeats 820000

def lower (T : R → R) (r : R) : R :=
  cs 0 * T (sn 0 * r) - sn 0 * T (cs 0 * r)

def cut : ℕ → (R → R) → R → R
  | 0, T => T
  | n + 1, T => lower (cut n T)

def spatial (i : I) (T : R → R) (r : R) := chart.d i (T r)

def cross (i : I) (T : R → R) (r : R) :=
  chart.d i (sn 0) * T (cs 0 * r) - chart.d i (cs 0) * T (sn 0 * r)

variable (T F : R → R) (i : I) (b : R) (n : ℕ)

theorem lower_add : lower (T+F) = lower T + lower F := by
  funext r
  simp only [lower,Pi.add_apply]
  ring

theorem lower_mul : lower (fun r => b*T r) = fun r => b * lower T r := by
  funext r
  simp only [lower]
  ring

theorem lower_spatial : lower (spatial i T) = spatial i (lower T) + cross i T := by
  funext r
  simp only [lower, spatial, cross, Pi.add_apply, map_sub, Derivation.leibniz, smul_eq_mul]
  ring

theorem lower_cross : lower (cross i T) = cross i (lower T) := by
  funext r
  simp only [lower,cross,mul_left_comm (cs 0) (sn 0) r]
  ring

theorem cut_add : cut n (T+F) = cut n T + cut n F := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cut, ih, lower_add, cut, cut]

theorem cut_mul : cut n (fun r => b*T r) = fun r => b * cut n T r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cut, ih, lower_mul, cut]

theorem cut_zero : cut n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cut, ih]; funext r; simp [lower]

theorem cut_succ_spatial :
    cut (n+1) (spatial i T) = spatial i (cut (n+1) T) +
      (fun r => ((n: R)+1) * cross i (cut n T) r) := by
  induction n with
  | zero =>
    simp only [cut,lower_spatial,Nat.cast_zero,zero_add,one_mul]
  | succ n ih =>
    rw [cut, ih, lower_add, lower_spatial, lower_mul, lower_cross]
    rw [← show cut (n+1) T = lower (cut n T) from rfl]
    funext r
    simp only [cut,Pi.add_apply,Nat.cast_succ]
    ring

theorem cut_later {T : R → R} {m n : ℕ} (h : cut m T = 0) (hmn : m ≤ n) :
    cut n T = 0 := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [cut, ih]; funext r; simp [lower]

theorem lower_linear : lower (fun r => b*r) = 0 := by
  funext r
  simp only [lower,Pi.zero_apply]
  ring

theorem cut_drop {T : R → R} {m : ℕ} (h : cut m T = 0) (i : I) :
    cut (m+1) (spatial i T) = 0 := by
  rw [cut_succ_spatial, cut_later h (Nat.le_succ _), h]
  funext r
  simp [spatial,cross]

def power : ℕ → R → R
  | 0 => id
  | n+1 => spatial 0 (power n)

theorem principal : cut n (power n) = fun r => (n.factorial:R)*r := by
  induction n with
  | zero => funext r; simp [power,cut]
  | succ n ih =>
    rw [power,cut_succ_spatial,cut,ih,lower_linear]
    funext r
    simp only [spatial, cross, Pi.add_apply, Pi.zero_apply, map_zero, zero_add, d_sn, d_cs,
      if_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((n:R)+1) * (n.factorial:R) * r * (sn 0 ^ 2 + cs 0 ^ 2) := by ring
      _ = _ := by rw [circle, mul_one]

#print axioms lower_spatial
#print axioms cut_succ_spatial
#print axioms cut_drop
#print axioms principal
end ADM.Quantum.ContactOrder
