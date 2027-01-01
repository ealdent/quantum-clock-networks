import TorusRicciTime

/-! # The expansion reading gives a unit timelike gradient -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open LatticeChart (shifted)

theorem clockValue_uniform (hp : Pure d) (hd : Ball s u.t d) (x y : Point) :
    clockValue u d x = clockValue u d y := by
  have hq : shifted (x-y) (g (u.z d)).q = (g (u.z d)).q := hp.metric_shift hd _
  have hP := hp.physical_shift hd (x-y)
  have he : eval x (g (u.z d)).w = eval y (g (u.z d)).w := by
    conv_lhs => rw [← add_sub_cancel y x]
    change (Real.sqrt (eval (y + (x - y)) (det (g (u.z d)).q)))⁻¹ =
      (Real.sqrt (eval y (det (g (u.z d)).q)))⁻¹
    conv_rhs => rw [← hq]
    rfl
  have hπ : eval x (pair (u.W d).P (g (u.z d)).q) =
      eval y (pair (u.W d).P (g (u.z d)).q) := by
    conv_rhs => rw [← hP,← hq]
    change eval x _ = eval (y + (x-y)) (pair (u.W d).P (g (u.z d)).q)
    rw [add_sub_cancel]
  rw [clockValue,clockValue,expansion,expansion,he,hπ]

variable {γ : ℝ → State} {t ε p : ℝ} {j : Fin 5}

/-- Evaluate on the events of the given solution. -/
def timeField (u : Atlas s c) (γ : ℝ → State) (e : Event) :=
  clockValue u (γ e.1) e.2

theorem spatial_zero (h : Clock u j p ε γ) (ht : t ∈ Ioo (-ε) ε)
    (x : Point) (i : I) : partialD (some i) (timeField u γ) (t,x) = 0 := by
  have he : (fun y => timeField u γ (t,y)) = fun _ => clockValue u (γ t) 0 :=
    funext fun y => clockValue_uniform (h.pure _ ht) (h.inside _ ht) y 0
  change fderiv ℝ (fun y => timeField u γ (t,y)) x (axis i) = 0
  rw [he]
  simp

theorem future (h : Clock u j p ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    partialD none (timeField u γ) (t,x) = |eval x (b.N (γ t))| := by
  have he : eval 0 (b.N (γ t)) = eval x (b.N (γ t)) := by
    rw [((h.pure _ ht).gauge (h.inside _ ht) b).1,map_smul,map_smul,map_one,map_one]
  rw [← he]
  exact (time_rate h b ht x).deriv

/-- Eikonal equation on the physical spacetime, with the actual reciprocal
metric. The level sets have no characteristic points. -/
theorem eikonal (h : Clock u j p ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    ∑ i : Axis, ∑ j : Axis, dual b γ i j (t,x) * partialD i (timeField u γ) (t,x) *
      partialD j (timeField u γ) (t,x) = -1 := by
  have hn := right_ne_zero_of_mul (b.oriented (γ t) x).ne
  simp only [Fintype.sum_option,spatial_zero h ht x,future h b ht x,
    mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  change -((eval x (b.N (γ t)))^2)⁻¹ * |eval x (b.N (γ t))| * |eval x (b.N (γ t))| = -1
  rw [mul_assoc,← sq,sq_abs,neg_mul,inv_mul_cancel₀ (pow_ne_zero _ hn)]

#print axioms clockValue_uniform
#print axioms eikonal
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
