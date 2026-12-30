import ModularTime.Harmonics

/-! Tune a finite Gibbs law at the allowed second moment. If the
uniform law already fits, use it. No limit of quantum states is taken. -/
namespace ModularTime.Lattice
open Real Finset PathClock PathMoments Matrix DateBit SignalInfo SignalRead MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n d : ℕ} {L : ℝ}
open Filter Topology

def lead (L : ℝ) := 1/2 + Real.log (L / √(2*π))
def boltz (b : ℝ) (k : ℤ) := Real.exp (-b * level k ^ 2)
def Z (s : Finset ℤ) (b : ℝ) := ∑ k ∈ s, boltz b k
def balance (s : Finset ℤ) (L b : ℝ) :=
  ∑ k ∈ s, boltz b k * (level k ^ 2 - L^2)
def p (s : Finset ℤ) (b : ℝ) (k : ℤ) := boltz b k / Z s b

variable {s : Finset ℤ} {b : ℝ}
theorem boltz_pos (b k) : 0 < boltz b k := Real.exp_pos _
theorem stationary (b) : boltz b 0 = 1 := by simp [boltz,level]
theorem Zpos (z : 0 ∈ s) (b) : 0 < Z s b :=
  sum_pos (fun k _ => boltz_pos b k) ⟨0,z⟩

theorem normalize (z : 0 ∈ s) (b) : ∑ k ∈ s, p s b k = 1 := by
  unfold p
  rw [← sum_div]
  exact div_self (Zpos z b).ne'

theorem vanish_high {k : ℤ} (h : k ≠ 0) :
    Tendsto (fun b => boltz b k) atTop (𝓝 0) := by
  have n : level k ≠ 0 := by unfold level;exact mul_ne_zero (by positivity) (by exact_mod_cast h)
  have u := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_of_ne_zero n))
  convert Real.tendsto_exp_atBot.comp u using 1
  funext t
  simp only [Function.comp_apply,id_eq,boltz]
  ring_nf

theorem choose (z : 0 ∈ s) (lo : 0 < L) :
    ∃ b, 0 ≤ b ∧ balance s L b ≤ 0 ∧ b * balance s L b = 0 := by
  have v : Tendsto (balance s L) atTop (𝓝 (-(L^2))) := by
    have e (k) (_ : k ∈ s) : Tendsto (fun b => boltz b k * (level k ^ 2-L^2))
        atTop (𝓝 (if k = 0 then -(L^2) else 0)) := by
      by_cases u : k = 0
      · subst k
        simp only [stationary,level,Int.cast_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,
          not_false_eq_true,zero_pow,zero_sub,one_mul,if_true]
        exact tendsto_const_nhds
      simpa only [if_neg u,zero_mul] using (vanish_high u).mul_const (level k^2-L^2)
    have a := tendsto_finset_sum s e
    simp only [sum_ite_eq',z,if_true] at a
    exact a
  rcases le_or_gt (balance s L 0) 0 with u|u
  · exact ⟨0,le_rfl,u,zero_mul _⟩
  obtain ⟨c,j,k⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (v.eventually (gt_mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos lo))))).exists
  have cont : Continuous (balance s L) := by unfold balance boltz; fun_prop
  obtain ⟨b,h,e⟩ := intermediate_value_Icc' j cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (balance s L c) (balance s L 0) from ⟨le_of_lt k,u.le⟩)
  exact ⟨b,h.1,e.le,by rw [e,mul_zero]⟩

theorem moment (z : 0 ∈ s) (L b : ℝ) :
    ∑ k ∈ s, p s b k * level k ^ 2 = L^2 + balance s L b / Z s b := by
  have e := Zpos z b
  unfold p balance
  simp only [mul_sub,sum_sub_distrib,← sum_mul,div_mul_eq_mul_div,← sum_div]
  change _ = _ + (_ - Z s b * L^2) / Z s b
  field_simp
  ring

theorem entropy (z : 0 ∈ s) (L b : ℝ) (e : b * balance s L b = 0) :
    -(∑ k ∈ s, p s b k * log (p s b k)) = b*L^2+log (Z s b) := by
  have a (k) : p s b k * log (p s b k) =
      -b * (p s b k * level k ^ 2) - p s b k * log (Z s b) := by
    have f : log (p s b k) = -b * level k ^ 2 - log (Z s b) := by
      rw [p,log_div (boltz_pos _ _).ne' (Zpos z _).ne',boltz,log_exp]
    rw [f]
    ring
  simp only [a,sum_sub_distrib,← mul_sum,← sum_mul,moment z L,normalize z]
  have w : b * (balance s L b / Z s b) = 0 := by rw [← mul_div_assoc,e,zero_div]
  linarith only [w]

end
end ModularTime.Lattice
