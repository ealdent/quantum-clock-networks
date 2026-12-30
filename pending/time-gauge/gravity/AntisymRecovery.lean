import AntisymCalibration

/-! # Metric reconstruction by scalar probe functions and their gradients -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

def raw (z : Q) (r s f : R) : R := (nu z)^3 * chart.dir ((g z).metricShift r s) f

theorem read_probe (z : Q) (r s f a : R) :
    region.read z (metricProbe r s f a) = a * raw z r s f := by
  have d : region.read z (directed r s f) = chart.dir (actual z r s) f := by
    simp only [directed,Electric.Chart.dir,map_sum,map_mul,Region.read_space,read_xi,read_c]
  rw [metricProbe,map_mul,Half.read_lapse,d,actual,Electric.Chart.scale_dir,← nu_sq,raw]
  unfold nu
  ring

def measuredTensor (z : Q) (x : Point) : Tensor ℝ :=
  fun i j => scale z x ^ 3 * eval x ((g z).b i j)

theorem component (z : Q) (x : Point) (i j : I) (s f : R)
    (hs : ∀ k : I, eval x (chart.d k s) = if k=j then 1 else 0)
    (hf : ∀ k : I, eval x (chart.d k f) = if k=i then 1 else 0) :
    eval x (raw z 1 s f) = measuredTensor z x i j := by
  rw [raw,map_mul,map_pow,entry z x i j s f hs hf]
  rfl

theorem tensor_det (z : Q) (x : Point) :
    det (measuredTensor z x) = scale z x ^ 13 := by
  calc
    _ = (scale z x ^ 3)^3 * det (atPoint (g z).b x) := by
      simp only [measuredTensor,det,atPoint,Matrix.of_apply]
      ring
    _ = _ := by rw [inv_det]; ring

theorem separate {z y : Q}
    (h : ∀ s f a, avg (a * raw z 1 s f) = avg (a * raw y 1 s f)) :
    (g z).q = (g y).q := by
  have e (x : Point) : measuredTensor z x = measuredTensor y x := by
    funext i j
    obtain ⟨s,hs⟩ := frame x j
    obtain ⟨f,hf⟩ := frame x i
    rw [← component z x i j s f hs hf,← component y x i j s f hs hf,detect_field (h s f)]
  have b : (g z).b = (g y).b := by
    funext i j
    apply eval_ext
    intro x
    have hs : scale z x = scale y x := by
      have he : scale z x ^ 13 = scale y x ^ 13 := by rw [← tensor_det,← tensor_det,e]
      rcases lt_trichotomy (scale z x) (scale y x) with p|p|p
      · exact False.elim ((pow_lt_pow_left₀ p (scale_pos z x).le
          (by decide : (13:ℕ)≠0)).ne he)
      · exact p
      exact False.elim ((pow_lt_pow_left₀ p (scale_pos y x).le
        (by decide : (13:ℕ)≠0)).ne he.symm)
    have q := congrFun (congrFun (e x) i) j
    rw [measuredTensor,measuredTensor,hs] at q
    exact mul_left_cancel₀ (pow_pos (scale_pos y x) 3).ne' q
  calc
    _ = ADM.act (g z).q (ADM.act (g y).b (g y).q) := by rw [(g y).inverse,act_delta]
    _ = _ := by rw [← b,← act_assoc,(g z).reverse,delta_act]

theorem depends_on_metric {z y : Q} (h : (g z).q = (g y).q) (r s f : R) :
    raw z r s f = raw y r s f := by
  have e : fixed z (phi y) = y := fixed_eq h
  have hg : g z = g y := (show g z = g (fixed z (phi y)) from rfl).trans (congrArg g e)
  have hn : nu z = nu y := (fixed_nu z (phi y)).symm.trans (congrArg nu e)
  rw [raw,raw,hg,hn]

/-- Every positive metric has a nonzero response for some fixed probes. -/
theorem nonzero_read (z : Q) : ∃ s f a, avg (a * raw z 1 s f) ≠ 0 := by
  by_contra! h
  have e (s f : R) : raw z 1 s f = 0 := avg_square _ (h s f _)
  have tz : measuredTensor z 0 = 0 := by
    funext i j
    obtain ⟨s,hs⟩ := frame 0 j
    obtain ⟨f,hf⟩ := frame 0 i
    rw [← component z 0 i j s f hs hf,e,map_zero]
    rfl
  have hd := tensor_det z 0
  rw [tz,show det (0:Tensor ℝ) = 0 by simp [det]] at hd
  exact (pow_pos (scale_pos z 0) 13).ne hd

#print axioms read_probe
#print axioms tensor_det
#print axioms separate
#print axioms depends_on_metric
#print axioms nonzero_read
end ADM.Quantum.Response.Antisym
