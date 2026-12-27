import Frontiers.signal_information.extensions.Probe

/-! Turn the matrix test into the family of scalar comparisons. -/
namespace SignalRead
open SignalInfo Matrix Finset
noncomputable section

variable {N : Type*} [Fintype N]

theorem sum_move (V : CMat N) (x z : N → ℝ) :
    ∑ j, x j * row V z j = ∑ k, row Vᴴ x k * z k := by
  unfold row
  simp only [Finset.mul_sum,Finset.sum_mul,adj_sq]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem hit {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    let z := (a-b) / den a b t
    2*(a-b)*z - den a b t*z^2 = rate a b t := by
  by_cases h : a = b
  · simp [h,rate]
  have p := den_pos ha hb h ht
  dsimp only [rate]
  field_simp
  ring

variable [DecidableEq N]

theorem evaluate (V W : Frame N) (x y z : N → ℝ) (t : ℝ) :
    let U := V.val * W.val
    let Z := probe V.val W.val z
    let a := row W.val x
    let b := row V.valᴴ y
    (∑ i, ∑ j, (2*(x i-y j)*cross (U j i) (Z j i) - den (x i) (y j) t * ‖Z j i‖^2)) =
      ∑ k, (2*(a k-b k)*z k - den (a k) (b k) t * z k^2) := by
  intro U Z a b
  let c := fun i j => cross (U j i) (Z j i)
  let q := fun i j => ‖Z j i‖^2
  have e₁ : ∑ i, ∑ j, x i*c i j = ∑ k, a k*z k := by
    simp_rw [← Finset.mul_sum]
    have e (i : N) : ∑ j, c i j = row W.valᴴ z i := (col_probe V W z i).1
    simp_rw [e,sum_move,conjTranspose_conjTranspose]
    rfl
  have e₂ : ∑ i, ∑ j, y j*c i j = ∑ k, b k*z k := by
    rw [sum_comm]
    simp_rw [← Finset.mul_sum]
    have e (j : N) : ∑ i, c i j = row V.val z j := (row_probe V.val W z j).1
    simp_rw [e,sum_move]
    rfl
  have e₃ : ∑ i, ∑ j, x i*q i j = ∑ k, a k*z k^2 := by
    simp_rw [← Finset.mul_sum]
    have e (i : N) : ∑ j, q i j = row W.valᴴ (fun k => z k^2) i := (col_probe V W z i).2
    simp_rw [e,sum_move,conjTranspose_conjTranspose]
    rfl
  have e₄ : ∑ i, ∑ j, y j*q i j = ∑ k, b k*z k^2 := by
    rw [sum_comm]
    simp_rw [← Finset.mul_sum]
    have e (j : N) : ∑ i, q i j = row V.val (fun k => z k^2) j := (row_probe V.val W z j).2
    simp_rw [e,sum_move]
    rfl
  have form (r s m n : ℝ) :
      2*(r-s)*m-den r s t*n = 2*(r*m)-2*(s*m) - ((1-t)*(s*n)+t*(r*n)) := by
    unfold den
    ring
  change (∑ i, ∑ j, (2*(x i-y j)*c i j - den (x i) (y j) t * q i j)) = _
  simp only [← Finset.mul_sum] at e₁ e₃
  simp only [form,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,e₁,e₂,e₃,e₄]

theorem quadratic (V W : Frame N) {x y : N → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (∑ k, rate (row W.val x k) (row V.valᴴ y k) t) ≤
    ∑ i, ∑ j, ‖(V.val * W.val) j i‖^2 * rate (x i) (y j) t := by
  let z := fun k => (row W.val x k - row V.valᴴ y k) / den (row W.val x k) (row V.valᴴ y k) t
  have h := evaluate V W x y z t
  have e : (∑ i, ∑ j, (2*(x i-y j)*cross ((V.val*W.val) j i) (probe V.val W.val z j i) -
      den (x i) (y j) t * ‖probe V.val W.val z j i‖^2)) =
      ∑ k, rate (row W.val x k) (row V.valᴴ y k) t :=
    h.trans (sum_congr rfl fun k _ => hit (row_ge _ hx k) (row_ge _ hy k) ht)
  rw [← e]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => square_bound (hx i) (hy j) ht _ _

end
end SignalRead
