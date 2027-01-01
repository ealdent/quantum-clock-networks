import HorizontalGaugeGradient
import HorizontalGaugeKinetic

/-! # Reading a translated position from invariant high differences

U = v/qᵢᵢ and B = v² qᵢᵢ.  The coefficient matrices in one normalized
matrix noise are U(I−2P) and 2B(I+P), with P a rank-one orthogonal
projection. The ratio of their powers determines the absolute U,
although every finite difference of U is insensitive to translations. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

def shape (a k : ℝ) (w : V) : Entry → ℝ :=
  fun ij => a * ((if ij.1 = ij.2 then 1 else 0) + k * w ij.1 * w ij.2)

theorem shape_sq (a k : ℝ) {w : V} (hw : Angular.sq w = 1) :
    (∑ ij : Entry, (shape a k w ij)^2) = a^2 * (3 + 2*k + k^2) := by
  rw [Fintype.sum_prod_type]
  simp [shape,Angular.sq,Fin.sum_univ_three] at hw ⊢
  linear_combination a^2 * (2*k + k^2*(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + 1)) * hw

structure Signal (U B : ℝ) (a b : ℕ → ℝ) : Prop where
  pos : 0 < U
  positive : 0 < B
  representation : ∃ c : ℝ, 0 < c ∧
    Tendsto (stat a) atTop (𝓝 (U^2 * c)) ∧
    Tendsto (stat b) atTop (𝓝 (8 * B^2 * c))

theorem signal {U B c : ℝ} {a b : ℕ → ℝ} {w : V} {X : ℕ → Entry → ℝ}
    (hu : 0 < U) (hb : 0 < B) (hc : 0 < c) (hw : Angular.sq w = 1)
    (h : Tail.White X (c / 3))
    (ha : Tendsto (fun n => a n - ∑ ij, shape U (-2) w ij * X n ij) atTop (𝓝 0))
    (hd : Tendsto (fun n => b n - ∑ ij, shape (2*B) 1 w ij * X n ij) atTop (𝓝 0)) :
    Signal U B a b := by
  have h1 := stable (h.linear (shape U (-2) w)) ha
  have h2 := stable (h.linear (shape (2*B) 1 w)) hd
  simp only [add_sub_cancel,shape_sq _ _ hw] at h1 h2
  refine ⟨hu,hb,c,hc,?_,?_⟩
  · convert h1 using 2
    ring
  · convert h2 using 2
    ring

def clip (x : ℝ) : ℝ := 1 / (1+x^2)

def gain (x : ℝ) : ℝ := (3*x/2) / (1+x^2)^2

theorem clip_deriv {f : ℝ → ℝ} {N : ℝ} (h : HasDerivAt f (-3*N/4) 0) :
    HasDerivAt (fun t => clip (f t)) (N * gain (f 0)) 0 := by
  have ht := ((h.pow 2).const_add 1).inv (by dsimp; positivity)
  simp only [Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub, pow_one] at ht
  simp only [clip,one_div,gain]
  convert ht using 1
  ring

theorem clip_bound (x : ℝ) : 0 < clip x ∧ clip x ≤ 1 :=
  ⟨one_div_pos.mpr (by positivity),(div_le_one (by positivity : 0 < 1+x^2)).mpr (by nlinarith)⟩

theorem gain_bound {x : ℝ} (hx : 0 < x) : 0 < gain x ∧ gain x ≤ 1 := by
  unfold gain
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  have h1 : 3*x/2 ≤ 1+x^2 := by nlinarith [sq_nonneg (x-1)]
  exact h1.trans (le_self_pow₀ (by nlinarith) (by decide))

def prediction (B : ℝ) (a b : ℕ → ℝ) (j : ℕ) : ℝ :=
  stat b j / (((1:ℝ)/2)^j + stat b j + 8 * B^2 * stat a j)

theorem prediction_bound (B : ℝ) (a b : ℕ → ℝ) (j : ℕ) :
    0 ≤ prediction B a b j ∧ prediction B a b j ≤ 1 := by
  have h1 := stat_nonneg a j
  have h2 := stat_nonneg b j
  unfold prediction
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  linarith [show 0 ≤ ((1:ℝ)/2)^j by positivity,show 0 ≤ 8 * B^2 * stat a j by positivity]

theorem Signal.converges {U B : ℝ} {a b : ℕ → ℝ} (h : Signal U B a b) :
    Tendsto (prediction B a b) atTop (𝓝 (clip U)) := by
  obtain ⟨c,hc,h1,h2⟩ := h.representation
  have h0 := h.positive
  have h3 : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht := h2.div ((h3.add h2).add (h1.const_mul (8*B^2))) (by positivity)
  rw [show clip U = 8 * B^2 * c / (0 + 8 * B^2 * c + 8 * B^2 * (U^2 * c)) by
    unfold clip
    field_simp
    ring]
  exact ht

#print axioms shape_sq
#print axioms signal
#print axioms clip_deriv
#print axioms Signal.converges
end Kinetic
end ADM.MovingGauge.Horizontal
