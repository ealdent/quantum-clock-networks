import TorusRicciCanonical
import TorusRicciGeometry

/-! # Components and inverse of the reconstructed spacetime line element -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

variable {γ : ℝ → State} {t ε : ℝ}

def coordinate : Axis → Tangent
  | none => (1,0)
  | some i => (0,axis i)

/-- Read the actual metric bilinear form, without assigning a zero shift. -/
def components (b : Gauge u) (γ : ℝ → State) : Form := fun i j p =>
  line b (γ p.1) p.2 (coordinate i) (coordinate j)

/-- Candidate inverse for the homogeneous branch. Its two inverse laws
will be verified on the open interval of the trajectory. -/
def dual (b : Gauge u) (γ : ℝ → State) : Form := fun i j p =>
  (data b γ p.2).inverse i j p

theorem components_eq (hp : Pure (γ t)) (hd : Ball s u.t (γ t)) (b : Gauge u)
    (x : Point) (i j : Axis) :
    components b γ i j (t,x) = (data b γ x).metric i j (t,x) := by
  have hx := (hp.gauge hd b).2
  have he (v : Tangent) : spatial b (γ t) x v = v.2 := by
    have hz : (fun k => eval x (b.shift (γ t) k)) = (0:Point) :=
      funext fun i => by rw [hx,Pi.zero_apply,map_zero,Pi.zero_apply]
    rw [spatial_eq,hz,smul_zero,add_zero]
  unfold components Slice.metric
  cases i <;> cases j <;>
    simp [coordinate,line_eq,he,Matrix.mulVec,dotProduct,axis,mul_ite,ite_mul,block,data]

theorem reciprocal (h : Trajectory u d ε γ) (b : Gauge u) (ht : t ∈ Ioo (-ε) ε)
    (x : Point) :
    Reciprocal (components b γ) (dual b γ) (t,x) ∧
    Reciprocal (dual b γ) (components b γ) (t,x) := by
  have he := components_eq (h.pure _ ht) (h.inside _ ht) b x
  have hc := (on_path h b ht x).self_of_nhds
  constructor
  · intro i j
    simp only [he]
    exact hc.reciprocal x i j
  · intro i j
    simp only [he]
    exact hc.reverse_reciprocal x i j

private theorem metric_constant (hp : Pure (γ t)) (hd : Ball s u.t (γ t)) (x y : Point) :
    atPoint (u.q (γ t)) x = atPoint (u.q (γ t)) y := by
  ext i j
  have he := LatticeChart.constant_entry (fun v => (hp.metric_shift hd v).symm) i j
  simp only [atPoint,Matrix.of_apply]
  rw [he,map_smul,map_smul,map_one,map_one]

private theorem inverse_constant (hp : Pure (γ t)) (hd : Ball s u.t (γ t)) (x y : Point) :
    atPoint (g (u.z (γ t))).b x = atPoint (g (u.z (γ t))).b y := by
  have h₁ : atPoint (g (u.z (γ t))).b x * atPoint (u.q (γ t)) y = 1 :=
    by rw [← metric_constant hp hd x y]; exact at_inverse _ _
  have h₂ : atPoint (u.q (γ t)) y * atPoint (g (u.z (γ t))).b y = 1 := at_reverse _ _
  exact left_inv_eq_right_inv h₁ h₂

private theorem lapse_constant (hp : Pure (γ t)) (hd : Ball s u.t (γ t)) (b : Gauge u)
    (x y : Point) : eval x (b.N (γ t)) = eval y (b.N (γ t)) := by
  rw [(hp.gauge hd b).1,map_smul,map_smul,map_one,map_one]

theorem components_at (hp : Pure (γ t)) (hd : Ball s u.t (γ t)) (b : Gauge u)
    (x y : Point) (i j : Axis) :
    components b γ i j (t,y) = (data b γ x).metric i j (t,y) := by
  rw [components_eq hp hd]
  unfold Slice.metric
  cases i <;> cases j <;> simp only [block,data,lapse_constant hp hd b y x,metric_constant hp hd y x]

theorem dual_at (hp : Pure (γ t)) (hd : Ball s u.t (γ t)) (b : Gauge u)
    (x y : Point) (i j : Axis) :
    dual b γ i j (t,y) = (data b γ x).inverse i j (t,y) := by
  unfold dual Slice.inverse
  cases i <;> cases j <;> simp only [block,data,lapse_constant hp hd b y x,inverse_constant hp hd y x]

#print axioms components_eq
#print axioms reciprocal
#print axioms components_at
#print axioms dual_at
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
