import HorizontalGaugeAlgebra

/-! # Mixed power from one metric entry and the volume

Use F=qᵢᵢ, v=√det q, b=v²F/(1+v²F) and U=v(1/F+6−3F).
Both Wₙ b and Wₙ U have zero variation along the bounded
kinetic probe. The cross power still reads v(1−F). -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded


def matrix (a k : ℝ) (w : V) : Entry → ℝ :=
  fun ij => a * (if ij.1 = ij.2 then 1 else 0) + k * w ij.1 * w ij.2

theorem matrix_sq (a k : ℝ) {w : V} (hw : Angular.sq w = 1) :
    (∑ ij : Entry, (matrix a k w ij)^2) = 3*a^2 + 2*a*k + k^2 := by
  rw [Fintype.sum_prod_type]
  simp [matrix,Angular.sq,Fin.sum_univ_three] at hw ⊢
  linear_combination (2*a*k + k^2*(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + 1)) * hw

def cross (a b : ℕ → ℝ) (j : ℕ) :=
  stat (fun n => a n + b n) j - stat a j - stat b j

structure Mixed (Y D : ℝ) (a b : ℕ → ℝ) : Prop where
  pos : 0 < D
  witness : ∃ c : ℝ, 0 < c ∧
    Tendsto (cross a b) atTop (𝓝 (32 * D * Y * c)) ∧
    Tendsto (stat b) atTop (𝓝 (8 * D^2 * c))

theorem mixed {Y D A k c : ℝ} {a b : ℕ → ℝ} {w : V} {X : ℕ → Entry → ℝ}
    (hd : 0 < D) (hc : 0 < c) (hw : Angular.sq w = 1)
    (hy : 2*A + k = 12*Y) (h : Tail.White X (c / 3))
    (ha : Tendsto (fun n => a n - ∑ ij, matrix A k w ij * X n ij) atTop (𝓝 0))
    (hb : Tendsto (fun n => b n - ∑ ij, matrix (2*D) (2*D) w ij * X n ij) atTop (𝓝 0)) :
    Mixed Y D a b := by
  have hab : Tendsto (fun n => (a n+b n) -
      ∑ ij, matrix (A+2*D) (k+2*D) w ij * X n ij) atTop (𝓝 0) := by
    have ht := ha.add hb
    rw [add_zero] at ht
    apply ht.congr
    intro n
    rw [sub_add_sub_comm,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun ij _ => by unfold matrix; ring
  have ha' := stable (h.linear (matrix A k w)) ha
  have hb' := stable (h.linear (matrix (2*D) (2*D) w)) hb
  have hab' := stable (h.linear (matrix (A+2*D) (k+2*D) w)) hab
  simp only [add_sub_cancel,matrix_sq _ _ hw] at ha' hb' hab'
  refine ⟨hd,c,hc,?_,?_⟩
  · convert (hab'.sub ha').sub hb' using 2
    linear_combination -8/3 * c * D * hy
  · convert hb' using 2
    ring

def predict (D : ℝ) (a b : ℕ → ℝ) (j : ℕ) :=
  D * cross a b j / (4 * (((1:ℝ)/2)^j + stat b j))

theorem Mixed.limit {Y D : ℝ} {a b : ℕ → ℝ} (h : Mixed Y D a b) :
    Tendsto (predict D a b) atTop (𝓝 Y) := by
  obtain ⟨c,hc,h1,h2⟩ := h.witness
  have hd := h.pos
  have h3 : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht := (h1.const_mul D).div ((h3.add h2).const_mul 4) (by positivity)
  rw [show Y = D * (32 * D * Y * c) / (4 * (0 + 8 * D^2 * c)) by field_simp; ring]
  exact ht

#print axioms mixed
#print axioms Mixed.limit
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
