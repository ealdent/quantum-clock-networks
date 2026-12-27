import Frontiers.path_capacity.extensions.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds

/-! The cost of an ordered list of density matrices is the sum of the
successive Bures angles. Pure replacement *decreases* that cost even for
a path with complex phases, repeated positions or noisy signals. -/
namespace PathCode
open Real Matrix Finset SignalInfo SignalRead
noncomputable section

variable {n : ℕ} {p : Fin n → ℝ} {E : Type} [Fintype E] [DecidableEq E]

def angle (R : Ensemble n E) (i j : Fin n) := arccos (root (R.state i) (R.state j))

def cost (R : Ensemble (n+1) E) := ∑ i : Fin n, angle R i.castSucc i.succ

theorem length_range : 0 < length ∧ length < π/2 := by
  unfold length
  constructor <;> linarith [Real.pi_gt_three]

theorem cosine_angle (R : Ensemble n E) (i j : Fin n) :
    cos (angle R i j) = root (R.state i) (R.state j) :=
  Real.cos_arccos (le_trans (by norm_num) (root_ge _ _))
    (root_le (R.ps i) (R.ps j) (R.tr i) (R.tr j))

theorem angle_eq {R : Ensemble n E} {i j : Fin n} {t : ℝ}
    (a : 0 ≤ t) (b : t ≤ π)
    (e : root (R.state i) (R.state j) = cos t) : angle R i j = t := by
  rw [angle,e,Real.arccos_cos a b]

theorem shorter [Nonempty E] (R : Ensemble (n+1) E) {p : Fin (n+1) → ℝ}
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) :
    ∃ x : SignalLab.Vectors (n+1) (n+1), ∃ u : SignalLab.Units x,
      (∀ i a, (x i a).im = 0) ∧ cost (pureSignals u) ≤ cost R ∧
      R.chi hp ≤ (pureSignals u).chi hp := by
  obtain ⟨x,u,r,c,h⟩ := replace_noise R hp sp
  exact ⟨x,u,r,Finset.sum_le_sum fun i _ => Real.antitone_arccos (c _ _),h⟩

theorem exact_root {G : RMat (Fin n)} {x : SignalLab.Vectors n n} (u : SignalLab.Units x)
    (hp : ∀ i, 0 < p i) (g : SignalLab.gram p x = toComplex G) {i j : Fin n} {c : ℝ}
    (hc : 0 ≤ c) (e : G i j = Real.sqrt (p i*p j)*c) :
    root ((pureSignals u).state i) ((pureSignals u).state j) = c := by
  rw [pure_root,SignalLab.closeness]
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne'
  rw [← SignalLab.gram_norm hp,g,toComplex,Matrix.map_apply,e,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hc)]

theorem real_code {G : RMat (Fin n)} (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (ps : G.PosSemidef) (diag : ∀ i, G i i = p i) :
    ∃ x : SignalLab.Vectors n n, ∃ u : SignalLab.Units x, (∀ i a, (x i a).im = 0) ∧
      SignalLab.gram p x = toComplex G ∧ (pureSignals u).chi hp = seriesEntropy G := by
  let c := fun i j => G i j / Real.sqrt (p i*p j)
  have f : G ∈ Feasible p c :=
    ⟨ps,diag,fun i j _ => (mul_div_cancel₀ (G i j)
      (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne').le⟩
  obtain ⟨x,u,r,g,_,v⟩ := real_signals hp sp f
  exact ⟨x,u,r,g,v⟩

end
end PathCode
