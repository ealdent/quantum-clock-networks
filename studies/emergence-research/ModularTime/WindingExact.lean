import ModularTime.WindingTail
import ModularTime.Pell

noncomputable section
namespace ModularTime.Windings
open Real

open MeasureTheory

theorem atScale {t B : ℝ} (irr : Irrational (4*t)) (p : 0 < C t * S t) (b : 1 ≤ B) :
    ∃ ρ h : ℝ, Scale t B ρ h := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3*B)
  let W := (Finset.Icc (-(m:ℤ)) m).erase 0
  have nz : W.Nonempty := by
    refine ⟨1,Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_Icc.mpr ?_⟩⟩
    have : 1 ≤ (m:ℝ) := by linarith
    have : 1 ≤ (m:ℤ) := by exact_mod_cast this
    omega
  let gap := fun q : ℤ => |4*t*q-round (4*t*q)|
  obtain ⟨i,hi,r⟩ := W.exists_min_image gap nz
  have g : 0 < gap i := by
    have ne := (Finset.mem_erase.mp hi).1
    exact abs_pos.mpr (sub_ne_zero.mpr (fun e => irr.ne_rational (round (4*t*i)) i
      ((eq_div_iff (by exact_mod_cast ne : (i:ℝ) ≠ 0)).mpr e)))
  have bp : 0 < B := by linarith
  refine ⟨gap i,gap i/(4096*B),p,b,(abs_sub_round _).trans (by norm_num),by positivity,
    by rw [mul_div_cancel₀ _ (by positivity : (4096:ℝ)*B ≠ 0)],?_⟩
  intro q j ne hq
  have e : q ∈ W := by
    have l : |(q:ℝ)| ≤ (m:ℝ) := hq.trans hm.le
    have k : |q| ≤ (m:ℤ) := by exact_mod_cast l
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_Icc.mpr (abs_le.mp k)⟩
  exact (r q e).trans (round_le _ j)

theorem fourSettings {t : ℝ} (irr : Irrational (4*t)) (p : 0 < C t * S t)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v d : ℝ)
    (a : entry μ u = 0) (b : entry μ v = C t) (c : entry μ (v-u) = S t) :
    1/8 < |entry μ d| ∨ 1/8 < |entry μ (d-u)| := by
  by_contra! small
  obtain ⟨B,hB,w,i,n,m,j⟩ := cutoff μ u v d
  obtain ⟨ρ,h,s⟩ := atScale irr p hB
  have y := five s (ε := 0) (u := u) (v := v) (by simp [a]) (by simp [b]) (by simp [c])
    small.1 small.2 i n m j
  exact not_lt.mpr (by positivity) y

end ModularTime.Windings

