import ColouredCubicFrequency

/-! # Two-sided estimates for power-law and logarithmic factors -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


def Comparable {ι : Type*} (f g : ι → ℝ) : Prop :=
  (∀ i, 0 < g i) ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ i, a * g i ≤ f i ∧ f i ≤ b * g i

namespace Comparable
variable {ι κ : Type*} {f g h j : ι → ℝ}

theorem pos (t : Comparable f g) (i : ι) : 0 < f i := by
  obtain ⟨hg,a,_,ha,_,e⟩ := t
  exact lt_of_lt_of_le (mul_pos ha (hg i)) (e i).1

theorem comp (t : Comparable f g) (u : κ → ι) :
    Comparable (fun i => f (u i)) (fun i => g (u i)) := by
  obtain ⟨hg,a,b,ha,hb,e⟩ := t
  exact ⟨fun i => hg (u i),a,b,ha,hb,fun i => e (u i)⟩

theorem mul (s : Comparable f g) (t : Comparable h j) :
    Comparable (fun i => f i * h i) (fun i => g i * j i) := by
  obtain ⟨hg,a,b,ha,hb,e⟩ := s
  obtain ⟨hj,c,d,hc,hd,z⟩ := t
  refine ⟨fun i => mul_pos (hg i) (hj i),a*c,b*d,mul_pos ha hc,mul_pos hb hd,fun i => ?_⟩
  rw [mul_mul_mul_comm a,mul_mul_mul_comm b]
  exact ⟨mul_le_mul (e i).1 (z i).1 (mul_pos hc (hj i)).le
    ((mul_pos ha (hg i)).le.trans (e i).1),
    mul_le_mul (e i).2 (z i).2 ((mul_pos hc (hj i)).le.trans (z i).1) (mul_pos hb (hg i)).le⟩

theorem rpow (t : Comparable f g) (p : ℝ) :
    Comparable (fun i => (f i)^p) (fun i => (g i)^p) := by
  have hf := t.pos
  obtain ⟨hg,a,b,ha,hb,e⟩ := t
  refine ⟨fun i => Real.rpow_pos_of_pos (hg i) p,?_⟩
  rcases le_total 0 p with h|h
  · refine ⟨a^p,b^p,by positivity,by positivity,fun i => ?_⟩
    rw [←Real.mul_rpow ha.le (hg i).le,←Real.mul_rpow hb.le (hg i).le]
    exact ⟨Real.rpow_le_rpow (mul_pos ha (hg i)).le (e i).1 h,
      Real.rpow_le_rpow (hf i).le (e i).2 h⟩
  · refine ⟨b^p,a^p,by positivity,by positivity,fun i => ?_⟩
    rw [←Real.mul_rpow hb.le (hg i).le,←Real.mul_rpow ha.le (hg i).le]
    exact ⟨Real.rpow_le_rpow_of_nonpos (hf i) (e i).2 h,
      Real.rpow_le_rpow_of_nonpos (mul_pos ha (hg i)) (e i).1 h⟩

theorem summable_iff (t : Comparable f g) : Summable f ↔ Summable g := by
  have hf := t.pos
  obtain ⟨hg,a,b,ha,_,e⟩ := t
  exact ⟨fun s => (summable_mul_left_iff ha.ne').mp
      (s.of_nonneg_of_le (fun i => (mul_pos ha (hg i)).le) fun i => (e i).1),
    fun s => (s.mul_left b).of_nonneg_of_le (fun i => (hf i).le) fun i => (e i).2⟩

end Comparable

def logEnergy (m : ℝ) (p : Pair) : ℝ := 1 + Real.log (1 + energy m p)

theorem energy_compare {m : ℝ} (hm : 0 < m) :
    Comparable (energy m) (fun p => 2^shell p) :=
  ⟨fun _ => by positivity,min m 1,3*(m+4),by positivity,by positivity,
    fun p => ⟨energy_lo hm p,energy_hi hm p⟩⟩

theorem log_compare {m : ℝ} (hm : 0 < m) :
    Comparable (logEnergy m) (fun p => (shell p:ℝ)+1) := by
  let a := min m 1
  let b := 1 + 3*(m+4)
  have ha : 0 < a := by unfold a; positivity
  have hb : 1 ≤ b := by unfold b; linarith
  have la : Real.log a ≤ 0 := Real.log_nonpos ha.le (min_le_right _ _)
  have lb := Real.log_nonneg hb
  have lt := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ld : 0 < 1 + Real.log 2 - Real.log a := by linarith
  refine ⟨fun _ => by positivity, Real.log 2 / (1+Real.log 2-Real.log a),
    1 + Real.log b + Real.log 2,div_pos lt ld,by positivity,fun p => ?_⟩
  have ep := energy_pos hm p
  have l := Real.log_nonneg (show 1 ≤ 1 + energy m p by linarith)
  have h₁ : a * 2^shell p ≤ 1+energy m p :=
    (energy_lo hm p).trans (le_add_of_nonneg_left zero_le_one)
  have h₂ : 1+energy m p ≤ b * 2^shell p := by
    unfold b
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ (by norm_num)) (energy_hi hm p)
  have t₁ := Real.log_le_log (by positivity) h₁
  have t₂ := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul ha.ne' (by positivity),Real.log_pow] at t₁
  rw [Real.log_mul (by linarith : b ≠ 0) (by positivity),Real.log_pow] at t₂
  unfold logEnergy
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ ld]
    nlinarith only [t₁,mul_nonneg (sub_nonneg.mpr (la.trans lt.le)) l]
  · nlinarith only [t₂,lt,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (shell p))
      (show 0 ≤ 1 + Real.log b by positivity)]

#print axioms Comparable.summable_iff
#print axioms energy_compare
#print axioms log_compare
end ADM.Quantum.HalfFock.ColouredCubic
