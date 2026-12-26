import ClockFlow.PredictQubit

/-! Three real rotations acting complex linearly on a qubit.
Each device, including the inverse, has a square root in the same group. -/
noncomputable section
namespace ClockFlow.SharpPrediction
open Real Finset

def c (g : Three) : ℝ := if g.toAdd=0 then 1 else -1/2
def s (g : Three) : ℝ := if g.toAdd=0 then 0 else if g.toAdd=1 then √3/2 else -(√3/2)

theorem trig (g : Three) : c g^2+s g^2=1 := by
  have u := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold c s
  split_ifs <;> linarith

theorem sums (g h : Three) : c (g*h)=c g*c h-s g*s h ∧ s (g*h)=s g*c h+c g*s h := by
  suffices ∀ i j : Fin 3, c (.ofAdd (i+j))=c (.ofAdd i)*c (.ofAdd j)-s (.ofAdd i)*s (.ofAdd j)
      ∧ s (.ofAdd (i+j))=s (.ofAdd i)*c (.ofAdd j)+c (.ofAdd i)*s (.ofAdd j) from
    this g.toAdd h.toAdd
  intro i j
  have q := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;>
    norm_num [c,s,Fin.add_def] <;> constructor <;> linarith

theorem has_root (g : Three) : ∃ h, h^(Fintype.card Bool).factorial=g := by
  refine ⟨g⁻¹,?_⟩
  exact (show ∀ x : Three, x⁻¹^(Fintype.card Bool).factorial=x from by decide) g

def rot (a b : ℝ) (v : Bit) := cell (a • v 0-b • v 1) (b • v 0+a • v 1)

theorem rot_inner (a b : ℝ) (n : a^2+b^2=1) (x y : Bit) :
    inner ℝ (rot a b x) (rot a b y)=inner ℝ x y := by
  simp only [split_inner,rot,cell_left,cell_right,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  linear_combination (inner ℝ (x 0) (y 0)+inner ℝ (x 1) (y 1))*n

theorem rot_product (a b c d : ℝ) (v : Bit) :
    rot (a*c-b*d) (b*c+a*d) v = rot a b (rot c d v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rot,Complex.real_smul] <;> ring

def thirds : Devices Three Bit where
  apply g := rot (c g) (s g)
  preserves g := rot_inner _ _ (trig g)
  one v := by
    apply PiLp.ext
    intro i
    have a : c 1=1 := if_pos rfl
    have b : s 1=0 := if_pos rfl
    fin_cases i <;> simp [a,b,rot]
  product g h v := by rw [(sums g h).1,(sums g h).2,rot_product]

end ClockFlow.SharpPrediction
