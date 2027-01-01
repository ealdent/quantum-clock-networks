import SplitNormalHartley
import SplitWickDomainPolarize

/-! # Escaping cosine and sine carriers, also after any fixed Hartley multiplier -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace Wave
open Wave.Cube (Frequency cas)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

private def along (k : Frequency) (j : ℤ) : Frequency := ![j,k 1,k 2]

private theorem along_eval (k : Frequency) (j : ℤ) (x : Point) :
    eval x (wave (along k j)) = cas (j * x 0) * cas (k 1 * x 1) * cas (k 2 * x 2) := by
  rw [wave_eval,Cube.wave,Fin.prod_univ_three]
  rfl

private theorem along_escapes (k : Frequency) (j : ℕ → ℤ) (h : Function.Injective j) :
    Escapes (fun n => wave (along k (j n))) :=
  Escapes.single _ (fun _ _ e => h (congrFun e 0))

private def cosPacket (k : Frequency) (n : ℕ) : R :=
  (1/2 : ℝ) • (wave (along k (k 0 + n)) + wave (along k (k 0 - n)))

private def sinPacket (k : Frequency) (n : ℕ) : R :=
  (1/2 : ℝ) • (wave (along k (n - k 0)) - wave (along k (-(n:ℤ) - k 0)))

private theorem cos_escapes (k : Frequency) : Escapes (cosPacket k) :=
  ((along_escapes k (fun n => k 0 + n) (by intro a b e; simpa using e)).add
    (along_escapes k (fun n => k 0 - n) (by intro a b e; simpa using e))).smul (1/2)

private theorem sin_escapes (k : Frequency) : Escapes (sinPacket k) :=
  ((along_escapes k (fun n => n - k 0) (by intro a b e; simpa using e)).sub
    (along_escapes k (fun n => -(n:ℤ) - k 0) (by intro a b e; simpa using e))).smul (1/2)

private theorem cos_eval (k : Frequency) (n : ℕ) (x : Point) :
    eval x (cosPacket k n) = eval x (wave k) * Real.cos (n * x 0) := by
  rw [cosPacket,map_smul,smul_eq_mul,map_add,along_eval,along_eval,wave_eval,Cube.wave,
    Fin.prod_univ_three]
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast,add_mul,sub_mul,cas,Real.cos_add,
    Real.cos_sub,Real.sin_add,Real.sin_sub]
  ring

private theorem sin_eval (k : Frequency) (n : ℕ) (x : Point) :
    eval x (sinPacket k n) = eval x (wave k) * Real.sin (n * x 0) := by
  rw [sinPacket,map_smul,smul_eq_mul,map_sub,along_eval,along_eval,wave_eval,Cube.wave,
    Fin.prod_univ_three]
  simp only [Int.cast_neg,Int.cast_sub,Int.cast_natCast,sub_mul,neg_mul,cas,Real.cos_sub,
    Real.sin_sub,Real.cos_neg,Real.sin_neg]
  ring

/-- The two carriers have first coordinate frequencies n and −n. Multiplying
either by a fixed tensor wave shifts these frequencies by a fixed integer. -/
theorem carrier_pair (k : Frequency) :
    ∃ a b : ℕ → R, Escapes a ∧ Escapes b ∧ Escapes (fun n => wave k * a n) ∧
      Escapes (fun n => wave k * b n) ∧ ∀ n, a n ^ 2 + b n ^ 2 = 1 := by
  have h0 (x : Point) : eval x (wave 0) = 1 := by simp [wave_eval,Cube.wave,cas]
  refine ⟨cosPacket 0,sinPacket 0,cos_escapes _,sin_escapes _,?_,?_,?_⟩
  · have e : (fun n => wave k * cosPacket 0 n) = cosPacket k := by
      funext n
      apply eval_ext
      intro x
      rw [map_mul,cos_eval,cos_eval,h0,one_mul]
    exact e.symm ▸ cos_escapes k
  · have e : (fun n => wave k * sinPacket 0 n) = sinPacket k := by
      funext n
      apply eval_ext
      intro x
      rw [map_mul,sin_eval,sin_eval,h0,one_mul]
    exact e.symm ▸ sin_escapes k
  intro n
  apply eval_ext
  intro x
  rw [map_add,map_pow,map_pow,map_one,cos_eval,sin_eval,h0,one_mul,one_mul,add_comm,
    Real.sin_sq_add_cos_sq]

#print axioms carrier_pair
end ADM.SplitWick.Domain
