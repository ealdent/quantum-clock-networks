import ModularTime.ChainFrame

noncomputable section
namespace ModularTime.Harmonics
open Real Set Filter Topology
open Finset
open scoped ComplexConjugate

variable {m p n k : ℕ} {e a b : ℝ} {x y B : ℕ → ℝ} {u v r : ℝ → ℂ}
  {w : ℝ → ℝ} {M N f g : ℝ → Seq}

structure Common (p n m : ℕ) (e : ℝ) (w : ℝ → ℝ) (u v : ℝ → ℂ)
    (M N f g : ℝ → Seq) (a b : ℝ) (x y : ℕ → ℝ) : Prop where
  frame : Frame p n e w u v
  shared : ∀ t, Prefix m (M t) (N t) (f t) (g t) (w t:ℂ) (u t) (v t)
  left : ∀ t, Reading n e a x t (f t)
  right : ∀ t, Reading n e b y t (g t)

variable (h : Common p n m e w u v M N f g a b x y)
include h

theorem Common.data (dx : Summable x) (dy : Summable y)
    (same : ∀ t, (M t (m+1)).re=(N t (m+1)).re) :
    let F := fun t => phase n e (u t) (v t) t
    observed p n F a x = observed p n F b y := by
  let F := fun t => phase n e (u t) (v t) t
  obtain ⟨i,j,q,_⟩ := h.frame.signal.properties
  have dense := sine_inter h.frame.dense (show 0 < n by omega)
  have cs (l : ℝ) (d : ℕ → ℝ) (dd : Summable d) :
      Continuous (observed p n F l d) :=
    ((scont n).mul ((continuous_const.mul (ccont p)).add (series_cont dd))).add
      (continuous_const.mul q.cont)
  have close := isClosed_eq (cs a x dx) (cs b y dy)
  have eq : {t | S n t ≠ 0} ∩ {t | w t ≠ 0} ⊆ {t | observed p n F a x t =
      observed p n F b y t} := by
    intro t z
    have o := compare (h.shared t) h.frame.side (h.frame.prev t) (h.left t)
      (h.right t) (rfl : F t=phase n e (u t) (v t) t)
    rw [same t,sub_self,eq_comm] at o
    exact sub_eq_zero.mp ((mul_eq_zero.mp o).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr z.2) z.1))
  funext t
  exact closure_minimal eq close (dense t)

/-- The comparison theorem from common local return equations. The two
devices need not have the same dimension or the same residual spectrum. -/
theorem Common.reconstruct (dx : HasSum x (1-a^2)) (dy : HasSum y (1-b^2))
    (ypos : ∀ k, 0 ≤ y k) (y0 : y 0=0) (x0 : ∀ k, k ≤ p → x k=0)
    (same : ∀ t, (M t (m+1)).re=(N t (m+1)).re)
    (pr : probe p n e x=probe p n e y) : a=b ∧ x=y :=
  resolve dx dy ypos y0 x0 h.frame.signal
    (h.data dx.summable dy.summable same) h.frame.side pr

theorem Common.terminal (left : a^2=1) (right : b^2=1) (xy : x=y) (ne : a ≠ b) :
    ∃ t, (M t (m+1)).re ≠ (N t (m+1)).re := by
  obtain ⟨i,j,q,t,z⟩ := h.frame.signal.properties
  have dense := sine_inter h.frame.dense (show 0 < n by omega)
  have o := isOpen_ne_fun q.cont (continuous_const (y := (0:ℝ)))
  obtain ⟨r,hit,d⟩ := dense.inter_open_nonempty _ o ⟨t,z⟩
  have v := compare (h.shared r) h.frame.side (h.frame.prev r) (h.left r)
      (h.right r) (rfl : phase n e (u r) (v r) r=phase n e (u r) (v r) r)
  refine ⟨r,sub_ne_zero.mp ?_⟩
  rw [v]
  apply mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr d.2) d.1)
  unfold observed
  rw [left,right,xy,add_sub_add_left_eq_sub,← sub_mul,← mul_sub]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne)) hit

end ModularTime.Harmonics

