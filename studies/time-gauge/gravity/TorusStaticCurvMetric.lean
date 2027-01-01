import TorusStaticCurvBounds

/-! # Verifying the smallness condition from the covariant metric alone

Use the inverse equation at a largest error entry, then control the
volume density by the elementary determinant expansion at the identity. -/
noncomputable section
namespace ADM.Quantum.TorusStaticCurv
open TorusSpace Filter Finset
open scoped Topology
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
open TorusLapse (Cap)
open LatticeAtlas (Free)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 900000

open TorusLapse (cap_mul cap_sum)
variable {x : Point} {z : Q} {A X : Tensor R} {r : ℝ}

theorem inverse_bound (hq : Cap x ((g z).q-delta) r) (hr : r ≤ 1/12) :
    Cap x ((g z).b-delta) (4*r) := by
  let f := fun p : I × I => |eval x (((g z).b-delta : Tensor R) p.1 p.2)|
  obtain ⟨p,_,hp⟩ := exists_max_image univ f univ_nonempty
  have hm : 0 ≤ f p := abs_nonneg _
  have h : Cap x ((g z).b-delta) (f p) := fun i j => hp (i,j) (mem_univ _)
  have hb : Cap x (g z).b (f p + 1) := by
    simpa only [sub_add_cancel] using h.plus (Cap.delta x)
  have he := hq.contract hb
  rw [sub_act,(g z).reverse,delta_act] at he
  have e : f p ≤ 3*(r*(f p + 1)) := by
    have u := he p.1 p.2
    simp only [f,Pi.sub_apply,map_sub] at u ⊢
    rwa [abs_sub_comm] at u
  exact h.le (by nlinarith [mul_le_mul_of_nonneg_right hr hm])

private theorem plus {a b m n : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ n) : |a+b| ≤ m+n :=
  (abs_add_le _ _).trans (add_le_add ha hb)

private theorem minus {a b m n : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ n) : |a-b| ≤ m+n :=
  (abs_sub _ _).trans (add_le_add ha hb)

private theorem det_cap (h : Cap x A r) : |eval x (det A)| ≤ 6*r*r*r := by
  simp only [det,map_add,map_mul,map_sub]
  refine (plus (minus
    (cap_mul (h 0 0) (minus (cap_mul (h 1 1) (h 2 2)) (cap_mul (h 1 2) (h 2 1))))
    (cap_mul (h 0 1) (minus (cap_mul (h 1 0) (h 2 2)) (cap_mul (h 1 2) (h 2 0)))))
    (cap_mul (h 0 2) (minus (cap_mul (h 1 0) (h 2 1)) (cap_mul (h 1 1) (h 2 0))))).trans ?_
  exact le_of_eq (by ring)

theorem det_bound (h : Cap x A r) (hr : r ≤ 1/12) :
    |eval x (det (A+delta) - 1)| ≤ 4*r := by
  have he : det (A+delta) - 1 = diag A +
      (A 0 0 * (A 1 1 + A 2 2) + (A 1 1*A 2 2 - A 1 2*A 2 1)
        - (A 0 1*A 1 0 + A 0 2*A 2 0)) + det A := by
    simp [det,diag,delta,Fin.sum_univ_three]
    ring
  have hn : 0 ≤ r := (abs_nonneg _).trans (h 0 0)
  have hq : |eval x (diag A)| ≤ 3*r := by
    rw [diag,map_sum]
    exact cap_sum fun i => h i i
  rw [he,map_add,map_add]
  simp only [map_sub,map_add,map_mul]
  refine (plus (plus hq (minus
    (plus (cap_mul (h 0 0) (plus (h 1 1) (h 2 2)))
      (minus (cap_mul (h 1 1) (h 2 2)) (cap_mul (h 1 2) (h 2 1))))
    (plus (cap_mul (h 0 1) (h 1 0)) (cap_mul (h 0 2) (h 2 0))))) (det_cap h)).trans ?_
  linarith only [hn,mul_le_mul_of_nonneg_left hr hn,
    mul_le_mul_of_nonneg_left hr (mul_nonneg hn hn)]

theorem volume_bound (hq : Cap x ((g z).q-delta) r) (hr : r ≤ 1/12) :
    |eval x ((g z).v-1)| ≤ 4*r := by
  have h := det_bound hq hr
  have hv := g_positive z x
  rw [sub_add_cancel,← g_square,map_sub,map_mul,map_one,
    show eval x (g z).v * eval x (g z).v - 1 =
      (eval x (g z).v-1)*(eval x (g z).v+1) by ring,
    abs_mul,abs_of_pos (show 0 < eval x (g z).v + 1 by linarith)] at h
  rw [map_sub,map_one]
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ eval x (g z).v+1)).trans h

theorem density_bound (hq : Cap x ((g z).q-delta) r) (hr : r ≤ 1/12) :
    Cap x ((g z).dens-delta) (10*r) := by
  have hn : 0 ≤ r := (abs_nonneg _).trans (hq 0 0)
  have hb := inverse_bound hq hr
  have hv := volume_bound hq hr
  have hu : Cap x (g z).b (4*r+1) := by simpa only [sub_add_cancel] using hb.plus (Cap.delta x)
  have e : (g z).dens-delta = ((g z).v-1) • (g z).b + ((g z).b-delta) := by
    funext i j
    simp only [Metric.dens,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [e]
  exact ((hu.by_scalar hv).plus hb).le (by nlinarith)

theorem near_of_metric (hq : ∀ x, Cap x ((g z).q - delta) (radius / 10)) : Near z := by
  have hr : radius / 10 ≤ 1/12 := by norm_num [radius]
  exact ⟨fun x => (inverse_bound (hq x) hr).le (by norm_num [radius]),
    fun x => (density_bound (hq x) hr).le (by norm_num [radius])⟩

theorem bounds_of_metric (hx : Free X)
    (hq : ∀ x, Cap x ((g z).q - delta) (1 / 256000)) :
    1/8 * energy X ≤ -coeff z X ∧ -coeff z X ≤ 1/2 * energy X := by
  have hr : (1:ℝ) / 256000 ≤ 1/12 := by norm_num
  obtain ⟨lo,hi⟩ := sharp_bounds hx (n := 1/25600) (z := z)
    (fun x => (inverse_bound (hq x) hr).le (by norm_num))
    (fun x => (density_bound (hq x) hr).le (by norm_num)) le_rfl
  exact ⟨lo,by linarith [energy_nonneg X]⟩

#print axioms inverse_bound
#print axioms det_bound
#print axioms volume_bound
#print axioms density_bound
#print axioms near_of_metric
#print axioms bounds_of_metric
end ADM.Quantum.TorusStaticCurv
