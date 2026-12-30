import ShapeAdvect

/-! A scalar on the spatial orbits inside the regular chart. The response
is strictly monotone along a future normal history with arbitrary shift. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open Set

private theorem recenter {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt (fun s => f (t+s)) d 0) :
    HasDerivAt f d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [zero_add,add_zero] using h

private theorem weighted_rate {F G : ℝ → R} {N : R} {X : Vec R}
    (hr : Variation F (Half.rate (1/2) X (F 0))) (ht : Variation G (chart.dir X (G 0) + N))
    (hp : 0 < avg (F 0 * F 0)) :
    HasDerivAt (fun s => avg (F s * (F s * G s)) / avg (F s * F s))
      (avg (F 0 * (F 0 * N)) / avg (F 0 * F 0)) 0 := by
  have hn := (hr.mul (hr.mul ht)).average
  have e (a b : R) :
      Half.rate (1/2) X a * (a*b) + a * (Half.rate (1/2) X a * b + a * (chart.dir X b + N)) =
      densityRate chart X (a*(a*b)) + a*(a*N) := by
    rw [Half.rate,densityRate,Electric.Chart.dir_mul,Electric.Chart.dir_mul]
    apply eval_ext
    intro y
    simp only [map_add,map_mul,map_smul,smul_eq_mul]
    ring
  rw [e,map_add,show ∀ f, avg (densityRate chart X f) = 0 from each_density chart X integral,
    zero_add] at hn
  have hd := invariant_overlap X hr hr
  have he := hn.div hd hp.ne'
  rw [mul_zero,sub_zero] at he
  have b (u : ℝ) : u * avg (F 0 * F 0) / avg (F 0 * F 0)^2 = u / avg (F 0 * F 0) := by
    field_simp
  rw [b] at he
  exact he

theorem MovingAt.reading {Z : ℝ → Q} {c : ℝ} {N : R} {X : Vec R} {t : ℝ}
    (h : MovingAt Z c N X t) (hc : c ≠ 0) (hz : Regular (Z t)) :
    HasDerivAt (fun s => reading (rate c) (Z s)) (weighted (Z t) N) t := by
  have he := weighted_rate (F:=fun s => reference (Z (t+s)))
    (G:=fun s => clock (rate c) (Z (t+s))) (N:=N) (X:=X)
    (by simpa only [add_zero] using h.transport_reference hz)
    (by simpa only [add_zero] using h.transport_clock hc hz)
    (by simpa only [add_zero] using normSq_pos hz)
  simp only [add_zero] at he
  apply recenter
  exact he

variable {Z : ℝ → Q} {c : ℝ} {N : ℝ → R} {X : ℝ → Vec R}

theorem Trajectory.reading_constant (h : Trajectory Z c (fun _ => 0) X) (hc : c ≠ 0)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, Regular (Z t)) :
    reading (rate c) (Z 1) = reading (rate c) (Z 0) := by
  apply same_ends (f:=fun s => reading (rate c) (Z s))
  intro t ht
  simpa only [weighted,mul_zero,map_zero,zero_div] using (h t ht).reading hc (hz t ht)

theorem Trajectory.reading_increases (h : Trajectory Z c N X) (hc : c ≠ 0)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, Regular (Z t))
    (hN : ∀ t ∈ Ioo (0:ℝ) 1, (∀ x, 0 ≤ eval x (N t)) ∧ N t ≠ 0) :
    reading (rate c) (Z 0) < reading (rate c) (Z 1) := by
  have hd t (ht : t ∈ Icc (0:ℝ) 1) := (h t ht).reading hc (hz t ht)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => reading (rate c) (Z s))
    (fun s => weighted (Z s) (N s)) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  rw [sub_zero,div_one] at he
  rw [← sub_pos,← he]
  exact weighted_pos (hz t (Ioo_subset_Icc_self ht)) (hN t ht).1 (hN t ht).2

#print axioms MovingAt.reading
#print axioms Trajectory.reading_constant
#print axioms Trajectory.reading_increases

end ADM.Quantum.ShapeTime
