import LocalHessianCover
import ChernBase

/-! # Positive affine scaling of the Levi-Civita connection at two points

Only the metric and its first two jets are related. The underlying metrics
and points need not be related by any global map. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

def Matches (r : ℝ) (x p : Point) (d : ℕ) (a b : R) : Prop :=
  eval p b = r^d * eval x a

variable {r : ℝ} {x p : Point} {d e : ℕ} {a b c f : R}

theorem Matches.add (ha : Matches r x p d a b) (hc : Matches r x p d c f) :
    Matches r x p d (a+c) (b+f) := by
  unfold Matches at *
  rw [map_add,map_add,ha,hc,mul_add]

theorem Matches.sub (ha : Matches r x p d a b) (hc : Matches r x p d c f) :
    Matches r x p d (a-c) (b-f) := by
  unfold Matches at *
  rw [map_sub,map_sub,ha,hc,mul_sub]

theorem Matches.mul (ha : Matches r x p d a b) (hc : Matches r x p e c f) :
    Matches r x p (d+e) (a*c) (b*f) := by
  unfold Matches at *
  rw [map_mul,map_mul,ha,hc,pow_add]
  ring

theorem Matches.sum {u v : I → R} (h : ∀ i, Matches r x p d (u i) (v i)) :
    Matches r x p d (∑ i, u i) (∑ i, v i) := by
  unfold Matches at *
  rw [map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem Matches.constant (r : ℝ) (x p : Point) (t : ℝ) :
    Matches r x p 0 (constR R t) (constR R t) := by
  change t = r^0*t
  rw [pow_zero,one_mul]

variable {m n : Metric chart}

private theorem raise_index (hq : ∀ i j, Matches r x p 2 (m.q i j) (n.q i j))
    {u v : Vec R} (d : ℕ) (h : ∀ i, Matches r x p (2+d)
      (∑ j, m.q i j * u j) (∑ j, n.q i j * v j)) (i : I) :
    Matches r x p d (u i) (v i) := by
  let A : Tensor ℝ := fun i j => eval p (n.b i j)
  let B : Tensor ℝ := fun i j => eval p (n.q i j)
  let w : Vec ℝ := fun j => eval p (v j) - r^d * eval x (u j)
  have hb : act A B = delta := by
    funext i j
    have e := congrArg (eval p) (congrFun (congrFun n.inverse i) j)
    simpa [A,B,act,delta,apply_ite] using e
  have he (l : I) : ∑ j, B l j * w j = 0 := by
    have h₁ := h l
    unfold Matches at h₁ hq
    simp only [map_sum,map_mul,Finset.mul_sum,pow_add] at h₁
    simp only [w,B,mul_sub,Finset.sum_sub_distrib]
    rw [sub_eq_zero,h₁]
    apply Finset.sum_congr rfl
    intro j _
    rw [hq]
    ring
  have hw := sum_hit A B hb w i
  simp only [he,mul_zero,Finset.sum_const_zero] at hw
  exact sub_eq_zero.mp hw.symm

private theorem first_pair (hq : ∀ l i j, Matches r x p 3
      (chart.d l (m.q i j)) (chart.d l (n.q i j))) (l i j : I) :
    Matches r x p 3 (firstKind chart m.q l i j) (firstKind chart n.q l i j) :=
  (Matches.constant r x p (1/2)).mul (((hq i l j).add (hq j l i)).sub (hq l i j))

private theorem first_pair_d (hq : ∀ k l i j, Matches r x p 4
      (chart.d k (chart.d l (m.q i j))) (chart.d k (chart.d l (n.q i j)))) (k l i j : I) :
    Matches r x p 4 (chart.d k (firstKind chart m.q l i j))
      (chart.d k (firstKind chart n.q l i j)) := by
  simp only [firstKind,Derivation.leibniz,smul_eq_mul,d_half,mul_zero,add_zero,map_add,map_sub]
  exact (Matches.constant r x p (1/2)).mul
    (((hq k i l j).add (hq k j l i)).sub (hq k l i j))

theorem connection (hq : ∀ i j, Matches r x p 2 (m.q i j) (n.q i j))
    (hd : ∀ l i j, Matches r x p 3 (chart.d l (m.q i j)) (chart.d l (n.q i j)))
    (l i j : I) : Matches r x p 1 (m.G l i j) (n.G l i j) := by
  apply raise_index hq (u := fun a => m.G a i j) (v := fun a => n.G a i j) 1 _ l
  intro a
  rw [← m.lower_first,← n.lower_first]
  exact first_pair hd a i j

private theorem lower_d (n : Metric chart) (k l i j : I) :
    ∑ a, n.q l a * chart.d k (n.G a i j) =
      chart.d k (firstKind chart n.q l i j) - ∑ a, n.G a i j * chart.d k (n.q l a) := by
  simp only [n.lower_first,map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,
    add_sub_cancel_right]

theorem connection_d (hq : ∀ i j, Matches r x p 2 (m.q i j) (n.q i j))
    (hd : ∀ l i j, Matches r x p 3 (chart.d l (m.q i j)) (chart.d l (n.q i j)))
    (hdd : ∀ k l i j, Matches r x p 4
      (chart.d k (chart.d l (m.q i j))) (chart.d k (chart.d l (n.q i j))))
    (k l i j : I) : Matches r x p 2 (chart.d k (m.G l i j)) (chart.d k (n.G l i j)) := by
  apply raise_index hq (u := fun a => chart.d k (m.G a i j))
    (v := fun a => chart.d k (n.G a i j)) 2 _ l
  intro a
  rw [lower_d,lower_d]
  exact (first_pair_d hdd k a i j).sub
    (Matches.sum fun b => (connection hq hd b i j).mul (hd k a b))

#print axioms connection
#print axioms connection_d
end ADM.Quantum.LocalHessian
