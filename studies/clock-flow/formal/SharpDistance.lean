import ClockFlow.Interpolation
import ClockFlow.Layers

/-! Explicit equality cases, in spectral coordinates. The distinguished
coordinate is the ground mode. A single ratio s tunes both probabilities. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Real Module
variable {m : ℕ} {t s : ℝ}

abbrev LineSpace (m : ℕ) := EuclideanSpace ℝ (Option (Fin (m+1)))

theorem line_dim (m : ℕ) : finrank ℝ (LineSpace m) = (m+1)+1 := by
  simp [finrank_euclideanSpace]

def coord (a : ℝ) (f : Fin (m+1) → ℝ) : LineSpace m := WithLp.toLp 2 (fun i => i.elim a f)

def lineOp (m : ℕ) (t : ℝ) : End ℝ (LineSpace m) where
  toFun x := WithLp.toLp 2 (fun i => i.elim t grid * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [mul_left_comm]

theorem line_power (t : ℝ) (x : LineSpace m) (i : Option (Fin (m+1))) (k : ℕ) :
    WithLp.ofLp ((lineOp m t ^ k) x) i = (i.elim t grid)^k * WithLp.ofLp x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',End.mul_apply]
    change i.elim t grid * WithLp.ofLp ((lineOp m t ^ k) x) i = _
    rw [ih,pow_succ',mul_assoc]

theorem line_symm (m : ℕ) (t : ℝ) : (lineOp m t).IsSymmetric := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  apply sum_congr rfl
  intro i _
  simp [lineOp]
  ring

def amp (t : ℝ) (j : Fin (m+1)) := √(wave m (grid j) * lagrange j t)
def start (m : ℕ) (t s : ℝ) : LineSpace m := coord 1 fun j => s * amp t j
def stop (m : ℕ) (t s : ℝ) : LineSpace m :=
  coord 1 fun j => -s⁻¹ * wave m (grid j) * amp t j

theorem sq_peak (hm : 0 < m) (j : Fin (m+1)) : wave m (grid j)^2 = 1 := by
  rw [grid_wave hm,← pow_mul,mul_comm,pow_mul]
  norm_num

theorem cross (hm : 0 < m) (ht : 1 < t) (hs : s ≠ 0) (i : Fin (m+1)) :
    WithLp.ofLp (stop m t s) (some i) * WithLp.ofLp (start m t s) (some i) = -lagrange i t := by
  have e : amp t i ^ 2 = _ := sq_sqrt (grid_mass hm ht i).le
  change (-s⁻¹ * wave m (grid i) * amp t i) * (s * amp t i) = _
  calc
    _ = -wave m (grid i) * (amp t i ^ 2) := by field_simp
    _ = _ := by rw [e,neg_mul,← mul_assoc,← sq,sq_peak hm,one_mul]

theorem line_moments (hm : 0 < m) (ht : 1 < t) (hs : s ≠ 0) (k : ℕ) :
    inner ℝ ((lineOp m t ^ k) (start m t s)) (stop m t s) = t^k +
      ∑ i : Fin (m+1), grid i^k * -lagrange i t := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_option]
  simp only [Pi.star_apply,star_trivial,line_power,Option.elim_none,Option.elim_some]
  congr 1
  · change (1:ℝ)*(t^k*1) = _
    ring
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,cross hm ht hs]

theorem sharp (hm : 0 < m) (ht : 1 < t) (hs : s ≠ 0) :
    Far (m+1) (lineOp m t) (start m t s) (stop m t s) := by
  have e (k : ℕ) (hk : k < m+1) :
      inner ℝ ((lineOp m t ^ k) (start m t s)) (stop m t s) = 0 := by
    rw [line_moments hm ht hs,(exact_moments hm t) k (by omega)]
    ring
  refine ⟨line_symm m t,e,?_⟩
  intro z
  apply missed (m := m) ht
  intro k hk
  have f : inner ℝ ((lineOp m t ^ k) (start m t s)) (stop m t s) = 0 := by
    rcases hk.eq_or_lt with rfl|k'
    · exact z
    exact e k k'
  rw [line_moments hm ht hs] at f
  linarith

end ClockFlow.Distance
