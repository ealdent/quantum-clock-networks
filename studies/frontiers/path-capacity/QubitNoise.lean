import Frontiers.path_capacity.extensions.QubitClassify
import Frontiers.path_capacity.extensions.ThreeLevels

/-! A bound on the prior mean of twice the square root of the determinant
can also be imposed. It follows, in particular, if each state is subject
to the same lower bound on this measure of mixing. -/
namespace PathQubit
open Real SignalRead PathCode Finset
noncomputable section

theorem shift {x y z : ℝ} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ z) (d : z ≤ 1) :
    ent z - ent y ≤ ent (z-y+x) - ent x := by
  rcases (b.trans c).eq_or_lt with e|e
  · have f : x = y := le_antisymm b (c.trans e.ge)
    rw [← f,sub_add_cancel]
  have u : x ∈ Set.Icc (0:ℝ) 1 := ⟨a,e.le.trans d⟩
  have v : z ∈ Set.Icc (0:ℝ) 1 := ⟨a.trans e.le,d⟩
  have q := sub_pos.mpr e
  have s := div_nonneg (sub_nonneg.mpr b) q.le
  have t := div_nonneg (sub_nonneg.mpr c) q.le
  have w : (y-x)/(z-x)+(z-y)/(z-x)=1 := by rw [← add_div];field_simp;ring
  have p := ent_concave.concaveOn.2 u v s t w
  have k := ent_concave.concaveOn.2 v u s t w
  simp only [smul_eq_mul] at p k
  rw [show (y-x)/(z-x)*x+(z-y)/(z-x)*z = z-y+x by field_simp;ring] at p
  rw [show (y-x)/(z-x)*z+(z-y)/(z-x)*x = y by field_simp;ring] at k
  nlinarith [congrArg (fun h => h*ent x) w,congrArg (fun h => h*ent z) w]

def noisyInfo (w L : ℝ) := ent (min 1 (1 - cos (usable L) ^ 2 + w^2)) - ent (w^2)

variable {L w : ℝ} {n : ℕ} (R : Ensemble (n+1) (Fin 2)) {p : Fin (n+1) → ℝ}
variable (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
include hp sp

theorem noise_ceiling (l : cost R ≤ L) (hw : 0 ≤ w) (m : w ≤ averageHeight R p) :
    R.chi hp ≤ noisyInfo w L := by
  have z := height_range (R.mix_pos hp) (trace_mix R sp)
  have e := spread R hp sp
  have q := domain R hp sp
  have t : averageHeight R p ^ 2 ≤ height (R.mix p)^2 := by linarith [q.1]
  have v : height (R.mix p)^2 ≤ 1 := by nlinarith [z.1,z.2]
  apply (difference R hp sp).trans
  apply (shift (sq_nonneg w) (pow_le_pow_left₀ hw m 2) t v).trans
  unfold noisyInfo
  apply sub_le_sub_right
  apply ent_strict.monotoneOn
  · exact ⟨by linarith [sq_nonneg w],by linarith [pow_le_pow_left₀ hw m 2]⟩
  · exact ⟨le_min zero_le_one (add_nonneg (square_range _).1 (sq_nonneg _)),min_le_left _ _⟩
  · exact le_min (by linarith [pow_le_pow_left₀ hw m 2]) (by linarith [floor R hp sp l])

theorem each (h : ∀ i, w ≤ height (R.state i)) : w ≤ averageHeight R p := by
  calc
    w = ∑ i, p i*w := by rw [← Finset.sum_mul,sp,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i).le

end
end PathQubit
