import LatticeChartVolume

/-! # Uniform smallness of the actual ADM curvature term -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)
variable {h : Mat E}

theorem Shape.first (hh : Shape h) (l i j : I) :
    Tame (fun t s => firstKind chart (g (base h t s)).q l i j) := by
  have he := (Tame.fixed Trig.half_const).mul
    ((((hh.modes l j).d i).param.add ((hh.modes l i).d j).param).sub
      ((hh.modes i j).d l).param)
  refine he.congr ?_
  filter_upwards [hh.metric] with t ht
  funext s
  simp [ht,firstKind,affine,delta,apply_ite]

theorem Shape.dfirst (hh : Shape h) (l i j k : I) :
    Tame (fun t s => chart.d k (firstKind chart (g (base h t s)).q l i j)) := by
  have he := (Tame.fixed Trig.half_const).mul
    (((((hh.modes l j).d i).d k).param.add (((hh.modes l i).d j).d k).param).sub
      (((hh.modes i j).d l).d k).param)
  refine he.congr ?_
  filter_upwards [hh.metric] with t ht
  funext s
  simp [ht,firstKind,affine,delta,apply_ite,Derivation.leibniz,half]

theorem Shape.connection (hh : Shape h) (a i j : I) :
    Tame (fun t s => (g (base h t s)).G a i j) := by
  change Tame (fun t s => levi chart (g (base h t s)).q (g (base h t s)).b a i j)
  unfold levi
  exact Tame.all fun l => (hh.b a l).mul (hh.first l i j)

theorem Shape.db (hh : Shape h) (k i j : I) :
    Tame (fun t s => chart.d k ((g (base h t s)).b i j)) := by
  have he (z : Q) : chart.d k ((g z).b i j) =
      -((∑ l, (g z).G i k l * (g z).b l j) + ∑ l, (g z).b i l * (g z).G j k l) :=
    eq_neg_of_add_eq_zero_left (congrFun (congrFun ((g z).db k) i) j)
  simp only [he]
  exact ((Tame.all (fun l => (hh.connection i k l).mul (hh.b l j))).add
    (Tame.all (fun l => (hh.b i l).mul (hh.connection j k l)))).neg

theorem Shape.dconnection (hh : Shape h) (k a i j : I) :
    Tame (fun t s => chart.d k ((g (base h t s)).G a i j)) := by
  change Tame (fun t s => chart.d k (levi chart (g (base h t s)).q (g (base h t s)).b a i j))
  simp only [levi,map_sum,Derivation.leibniz,smul_eq_mul]
  exact Tame.all fun l => ((hh.b a l).mul (hh.dfirst l i j k)).add
    ((hh.first l i j).mul (hh.db k a l))

theorem Shape.ricci (hh : Shape h) (i j : I) :
    Tame (fun t s => ADM.ricci chart (g (base h t s)).G i j) := by
  let G := hh.connection
  let DG := hh.dconnection
  simp only [ADM.ricci,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,dT,trace,
    diag,act,slice,jac,map_sum,smul_eq_mul]
  exact (Tame.all fun k =>
    ((DG k k i j).add ((Tame.all fun l => G l k l).mul (G k i j))).sub
    (Tame.all fun l => (G k i l).mul (G l k j))).sub
    (Tame.all fun l => DG i l j l)

theorem Shape.curvature (hh : Shape h) :
    Small (fun t s => (g (base h t s)).v * (g (base h t s)).ric) := by
  have hr : Tame (fun t s => (g (base h t s)).ric) := by
    unfold Metric.ric pair
    exact Tame.all fun i => Tame.all fun j => (hh.b i j).mul (hh.ricci i j)
  apply (hh.volume.mul hr).small
  intro s
  simp only [base,path_start,Metric.ric,HJ.origin_ricci,pair_zero,mul_zero]

#print axioms Shape.curvature
end ADM.Quantum.LatticeChart
