import LatticeLiftSplit

/-! # Regularity of the ADM curvature along the linear metric path

The inverse derivative is obtained from metric compatibility. No
independent regularity assumption on a formal curvature source is used. -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000

variable {h : Tensor R}

def MatrixTaylor (h : Tensor R) (A : ℝ → Tensor R) := ∀ i j, Taylor h (fun t => A t i j)

theorem MatrixTaylor.fixed {A : Tensor R} (ha : Fourier A) :
    MatrixTaylor h (fun _ => A) := fun i j => .fixed (ha i j)

theorem MatrixTaylor.add {A B : ℝ → Tensor R} (ha : MatrixTaylor h A) (hb : MatrixTaylor h B) :
    MatrixTaylor h (fun t => A t + B t) := fun i j => (ha i j).add (hb i j)

theorem MatrixTaylor.param_mul {A : ℝ → Tensor R} (ha : MatrixTaylor h A) (n : ℕ) :
    MatrixTaylor h (fun t => t^n • A t) := fun i j => (ha i j).param_mul n

theorem MatrixTaylor.paired {A B : ℝ → Tensor R} (ha : MatrixTaylor h A) (hb : MatrixTaylor h B) :
    Taylor h (fun t => pair (A t) (B t)) := by
  unfold pair
  exact Taylor.all fun i => Taylor.all fun j => (ha i j).mul (hb i j)

theorem MatrixTaylor.both {A B : ℝ → Tensor R} (ha : MatrixTaylor h A) (hb : MatrixTaylor h B) :
    MatrixTaylor h (fun t => ADM.both (A t) (B t)) := by
  intro i j
  unfold ADM.both
  exact Taylor.all fun k => (ha i k).mul (Taylor.all fun l => (ha j l).mul (hb k l))

theorem path_metric (hh : Transverse h) : MatrixTaylor h (fun t => (g (path h t)).q) :=
  fun i j => (path_entry hh i j).reg

theorem path_cofactor (hh : Transverse h) :
    MatrixTaylor h (fun t => cof (g (path h t)).q) := by
  intro i j
  have he (a b c d e f k l : I) : Taylor h (fun t =>
      (g (path h t)).q a b * (g (path h t)).q c d -
      (g (path h t)).q e f * (g (path h t)).q k l) :=
    ((path_metric hh a b).mul (path_metric hh c d)).sub
      ((path_metric hh e f).mul (path_metric hh k l))
  fin_cases i <;> fin_cases j <;> simp [cof] <;> exact he _ _ _ _ _ _ _ _

theorem path_inverse (hh : Transverse h) : MatrixTaylor h (fun t => (g (path h t)).b) :=
  fun i j => (Taylor.inverse.mul .inverse).mul (path_cofactor hh i j)

theorem first_poly (hh : Transverse h) (l i j : I) :
    Trig (firstKind chart h l i j) := Trig.half_const.mul
      ((((hh.trig l j).d i).add ((hh.trig l i).d j)).sub ((hh.trig i j).d l))

theorem first_rate (hh : Transverse h) (l i j : I) :
    ∀ᶠ t in 𝓝 (0:ℝ), firstKind chart (g (path h t)).q l i j = t • firstKind chart h l i j := by
  filter_upwards [path_q hh.sym] with t ht
  simp [ht,firstKind,delta,apply_ite]
  rw [← smul_add,← smul_sub,mul_smul_comm]

theorem path_first (hh : Transverse h) (l i j : I) :
    Taylor h (fun t => firstKind chart (g (path h t)).q l i j) := by
  refine ((Taylor.fixed (first_poly hh l i j)).param_mul 1).congr ?_
  filter_upwards [first_rate hh l i j] with t ht
  simp only [ht,pow_one]

theorem path_dfirst (hh : Transverse h) (l i j k : I) :
    Taylor h (fun t => chart.d k (firstKind chart (g (path h t)).q l i j)) := by
  refine ((Taylor.fixed ((first_poly hh l i j).d k)).param_mul 1).congr ?_
  filter_upwards [first_rate hh l i j] with t ht
  simp only [ht,pow_one,Derivation.map_smul]

theorem path_connection (hh : Transverse h) (a i j : I) :
    Taylor h (fun t => (g (path h t)).G a i j) := by
  change Taylor h (fun t => levi chart (g (path h t)).q (g (path h t)).b a i j)
  unfold levi
  exact Taylor.all fun l => (path_inverse hh a l).mul (path_first hh l i j)

theorem path_dinverse (hh : Transverse h) (k i j : I) :
    Taylor h (fun t => chart.d k ((g (path h t)).b i j)) := by
  let B := path_inverse hh
  let G := path_connection hh
  have he (z : Q) : chart.d k ((g z).b i j) =
      -((∑ l, (g z).G i k l * (g z).b l j) + ∑ l, (g z).b i l * (g z).G j k l) :=
    eq_neg_of_add_eq_zero_left (congrFun (congrFun ((g z).db k) i) j)
  simp only [he]
  exact ((Taylor.all (fun l => (G i k l).mul (B l j))).add
    (Taylor.all (fun l => (B i l).mul (G j k l)))).neg

theorem path_dconnection (hh : Transverse h) (k a i j : I) :
    Taylor h (fun t => chart.d k ((g (path h t)).G a i j)) := by
  change Taylor h (fun t => chart.d k (levi chart (g (path h t)).q (g (path h t)).b a i j))
  simp only [levi,map_sum,Derivation.leibniz,smul_eq_mul]
  exact Taylor.all fun l => ((path_inverse hh a l).mul (path_dfirst hh l i j k)).add
    ((path_first hh l i j).mul (path_dinverse hh k a l))

theorem path_ricci (hh : Transverse h) : MatrixTaylor h (fun t => ricci chart (g (path h t)).G) := by
  intro i j
  let G := path_connection hh
  let DG := path_dconnection hh
  simp only [ricci,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,dT,trace,
    diag,act,slice,jac,map_sum,smul_eq_mul]
  exact (Taylor.all fun k =>
    ((DG k k i j).add ((Taylor.all fun l => G l k l).mul (G k i j))).sub
    (Taylor.all fun l => (G k i l).mul (G l k j))).sub
    (Taylor.all fun l => DG i l j l)

theorem path_scalar (hh : Transverse h) : Taylor h (fun t => (g (path h t)).ric) :=
  (path_inverse hh).paired (path_ricci hh)

#print axioms path_scalar
end ADM.Quantum.LatticeLift
