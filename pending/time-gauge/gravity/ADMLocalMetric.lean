import ADMConfigurations

/-! # The metric as a function of the full configuration

The fields here live in the algebra of smooth local expressions. Evaluation
recovers the metric constructed directly from periodic functions. The
velocities below are derivatives along actual curves in configuration
space, identified by uniqueness of the pointwise first variation.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

def scalar : L := region.coordinateField none

private def localQ : Tensor L := fun i j => region.coordinateField (some (i,j))

private theorem eval_q (z : Q) (i j : I) :
    region.read z (localQ i j) = (g z).q i j := rfl

private theorem local_sym : Sym localQ := by
  intro i j
  exact region.extForm fun z => (g z).sq i j

private theorem eval_det (z : Q) :
    region.read z (det localQ) = det (g z).q := by
  simp only [det, map_sub, map_add, map_mul, eval_q]

private theorem det_pos (z : Q) (x : Point) : 0 < eval x (region.read z (det localQ)) := by
  rw [eval_det]
  exact (admissible z).2.2.2 x

private def localW : L := region.invRoot (det localQ) det_pos
private def localV : L := det localQ * localW

private theorem eval_w (z : Q) : region.read z localW = (g z).w := by
  apply eval_ext
  intro x
  rw [localW, Region.read_root, Density.root_eval (det_pos z), eval_det]
  rfl

private theorem eval_v (z : Q) : region.read z localV = (g z).v := by
  rw [localV, map_mul, eval_det, eval_w, ← g_square, mul_assoc, (g z).volume, mul_one]

private theorem local_square : localV * localV = det localQ := by
  apply region.extForm
  intro z
  rw [map_mul, eval_v, eval_det, g_square]

private theorem local_reciprocal : localV * localW = 1 := by
  apply region.extForm
  intro z
  rw [map_mul, eval_v, eval_w, map_one, (g z).volume]

def metric : Metric region.space :=
  fromMetric region.space localQ localV localW local_sym local_square local_reciprocal

theorem metric_square : metric.v * metric.v = det metric.q := local_square

@[simp] theorem read_q (z : Q) (i j : I) :
    region.read z (metric.q i j) = (g z).q i j := eval_q z i j

@[simp] theorem read_scalar (z : Q) : region.read z scalar = phi z := rfl

@[simp] theorem read_w (z : Q) : region.read z metric.w = (g z).w := eval_w z

@[simp] theorem read_v (z : Q) : region.read z metric.v = (g z).v := eval_v z

theorem read_det (z : Q) : region.read z (det metric.q) = det (g z).q := eval_det z

private theorem map_cof {S T : Type} [CommRing S] [CommRing T]
    (f : S →+* T) (q : Tensor S) (i j : I) :
    f (cof q i j) = cof (fun a b => f (q a b)) i j := by
  fin_cases i <;> fin_cases j <;> simp [cof]

@[simp] theorem read_b (z : Q) (i j : I) :
    region.read z (metric.b i j) = (g z).b i j := by
  change region.read z (invMetric metric.q metric.w i j) = invMetric (g z).q (g z).w i j
  have e : region.read z (cof metric.q i j) = cof (g z).q i j := by
    have a := map_cof (region.read z).toRingHom metric.q i j
    change region.read z (cof metric.q i j) =
      cof (fun a b => region.read z (metric.q a b)) i j at a
    simpa only [read_q] using a
  simp only [invMetric, Pi.smul_apply, smul_eq_mul, map_mul, read_w, e]

@[simp] theorem read_G (z : Q) (a i j : I) :
    region.read z (metric.G a i j) = (g z).G a i j := by
  change region.read z (levi region.space metric.q metric.b a i j) =
    levi chart (g z).q (g z).b a i j
  simp only [levi, firstKind, half, map_sum, map_mul, map_sub, map_add, AlgHom.commutes,
    Region.read_space, read_q, read_b]

@[simp] theorem velocity_q (z : Q) (h : Fields J) (i j : I) :
    region.velocity z (metric.q i j) h = (unpack (project region.flip h)).1 i j :=
  region.velocity_coord z h (some (i,j))

@[simp] theorem velocity_scalar (z : Q) (h : Fields J) :
    region.velocity z scalar h = (unpack (project region.flip h)).2 :=
  region.velocity_coord z h none

theorem velocity_det (z : Q) (h : Fields J) :
    region.velocity z (det metric.q) h = pair (cof (g z).q) (unpack (project region.flip h)).1 := by
  let q := fun t => (g (region.move z h t)).q
  have d (i j : I) : JetVariation (fun t => q t i j) ((unpack (project region.flip h)).1 i j) := by
    simpa only [q, read_q, velocity_q] using region.jet z (metric.q i j) h
  apply region.unique
  simpa only [q, Region.start, read_det] using det_jet (q := q) d

private theorem volume_rate (z : Q) (H : Tensor R) :
    (g z).dv (both (g z).b H) * (g z).v + (g z).v * (g z).dv (both (g z).b H) =
      pair (cof (g z).q) H := by
  have e := Torus.volume_jet (g z).q (g z).sq (admissible z).2.2.2 (both (g z).b H)
  rw [both_cancel _ _ (g z).reverse, det_expansion] at e
  exact congrArg Prod.snd e

private theorem cancel_volume (z : Q) (a b : R) (e : (g z).v * a = (g z).v * b) : a = b := by
  have d := congrArg ((g z).w * ·) e
  simpa only [← mul_assoc, mul_comm (g z).w (g z).v, (g z).volume, one_mul] using d

private theorem cancel_two {R : Type} [CommRing R] [Algebra ℝ R] (a b : R) (e : a + a = b + b) : a = b := by
  linear_combination half R * e - (a-b) * (two_half (R := R))

@[simp] theorem velocity_v (z : Q) (h : Fields J) :
    region.velocity z metric.v h = (g z).dv (both (g z).b (unpack (project region.flip h)).1) := by
  have e := congrArg (fun f => region.velocity z f h) metric_square
  simp only [Region.velocity_mul, read_v, velocity_det, ← volume_rate z] at e
  apply cancel_volume z
  apply cancel_two
  simpa only [mul_comm (g z).v] using e

private theorem cancel_sum {R : Type} [CommRing R] {a b c : R}
    (e : a + b = 0) (f : a + c = 0) : b = c := add_left_cancel (e.trans f.symm)

@[simp] theorem velocity_w (z : Q) (h : Fields J) :
    region.velocity z metric.w h = (g z).dw (both (g z).b (unpack (project region.flip h)).1) := by
  have e := congrArg (fun f => region.velocity z f h) metric.volume
  have hz : region.velocity z 1 h = 0 := by
    apply region.unique
    simp only [map_one]
    exact JetVariation.const _
  simp only [Region.velocity_mul, read_v, read_w, velocity_v, hz] at e
  apply cancel_volume z
  exact cancel_sum e ((g z).reciprocal_change _)

#print axioms metric_square
#print axioms read_q
#print axioms read_v
#print axioms read_w
#print axioms read_b
#print axioms read_G
#print axioms velocity_q
#print axioms velocity_scalar
#print axioms velocity_det
#print axioms velocity_v
#print axioms velocity_w
end ADM.Quantum
