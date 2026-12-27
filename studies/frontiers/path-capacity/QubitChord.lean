import Frontiers.path_capacity.extensions.QubitPlaces

/-! Straighten a list of length at most a right angle onto the central
arc [-L,L]. Keeping each signal at its own accumulated length can only
decrease the doubled-angle cosine. -/
namespace PathQubit
open Real SignalRead PathCode Finset
noncomputable section

def turn (L x : ℝ) := 2*x-L
variable {x y L a : ℝ}

theorem center (h : x ∈ Set.Icc (0:ℝ) L) : |turn L x| ≤ L := by
  rw [abs_le,turn]
  constructor <;> linarith [h.1,h.2]

theorem project (hi : L ≤ π/2) (h : x ∈ Set.Icc (0:ℝ) L) :
    cos L ≤ cos (turn L x) := by
  rw [← Real.cos_abs (turn L x)]
  have e := center h
  exact Real.antitoneOn_cos ⟨abs_nonneg _,by linarith [pi_pos]⟩
    ⟨(abs_nonneg _).trans e,by linarith [pi_pos]⟩ e

theorem interior (hi : L ≤ π/2) (h : x ∈ Set.Ioo (0:ℝ) L) :
    cos L < cos (turn L x) := by
  rw [← Real.cos_abs (turn L x)]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
    (abs_lt.mpr ⟨by unfold turn;linarith [h.1],by unfold turn;linarith [h.2]⟩)

theorem straighten (hi : L ≤ π/2) (h : x ∈ Set.Icc (0:ℝ) L) (k : y ∈ Set.Icc (0:ℝ) L)
    (u : 0 ≤ a) (v : a ≤ |y-x|) : cos (turn L x - turn L y) ≤ cos (2*a) := by
  have t : |y-x| ≤ L := abs_le.mpr ⟨by linarith [h.2,k.1],by linarith [h.1,k.2]⟩
  rw [← Real.cos_abs,show turn L x - turn L y = 2*(x-y) by unfold turn;ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm]
  exact Real.antitoneOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)

theorem combine {n : ℕ} (p t : Fin n → ℝ) :
    pairs p (fun i j => cos (t i - t j)) =
    (∑ i, p i*cos (t i))^2 + (∑ i, p i*sin (t i))^2 := by
  rw [sq,sq,← tensor,← tensor]
  simp only [pairs,cos_sub,mul_add,Finset.sum_add_distrib]

variable {n : ℕ} (R : Ensemble (n+1) (Fin 2)) {p : Fin (n+1) → ℝ}
variable (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (l : cost R ≤ L) (hi : L ≤ π/2)

def C (p : Fin (n+1) → ℝ) (L : ℝ) := ∑ i, p i * cos (turn L (place R i))
def S (p : Fin (n+1) → ℝ) (L : ℝ) := ∑ i, p i * sin (turn L (place R i))

include l in
theorem in_range (i : Fin (n+1)) : place R i ∈ Set.Icc (0:ℝ) L :=
  ⟨(arrived R i).1,(arrived R i).2.trans l⟩

include hp sp l hi

theorem projected : cos L ≤ C R p L := by
  calc
    cos L = ∑ i, p i * cos L := by rw [← Finset.sum_mul,sp,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (project hi (in_range R l i)) (hp i).le

theorem chord : (C R p L)^2 + (S R p L)^2 ≤ 2 * meanFidelity R p - 1 := by
  unfold C S
  rw [← combine,← mean_cosine R sp]
  exact compare hp fun i j => straighten hi (in_range R l i) (in_range R l j)
    (arccos_nonneg _) (distance R i j)

theorem projection_bound : cos L ^ 2 ≤ 2 * meanFidelity R p - 1 := by
  have u := projected R hp sp l hi
  have v := Real.cos_nonneg_of_mem_Icc
    (show L ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [(in_range R l 0).1,
      (in_range R l 0).2,pi_pos],hi⟩)
  exact (pow_le_pow_left₀ v u 2).trans
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (chord R hp sp l hi))

end
end PathQubit
