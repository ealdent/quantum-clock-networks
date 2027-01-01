import TorusComplementPoisson

/-! # Solving flat trace and divergence by three real scalar equations -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Complementary
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout readout_rapid total total_free synth_wave)
open TensorForm (K K_pos K_ge_one Ray Forward forward_ne shift)
open LatticeGauge (parts strain strain_entry)
open TorusLapse (flatGauge metricRate Cap)
open TorusMetric (drift bend)
variable {s c : ℝ} {d : State} {u : Atlas s c}

open LatticeGauge (trace_strain)

theorem scalar_aux (T r : R) (hr : avg r = 0) :
    ∃ f g : R, 3*f + 2*g = T ∧ avg g = 0 ∧ lap (f + g + g) = lap r := by
  let g := (1/4:ℝ) • (3*r - T + avg T • (1:R))
  let f := (1/3:ℝ) • (T - 2*g)
  refine ⟨f,g,?_,?_,?_⟩
  · apply eval_ext
    intro x
    simp only [f,map_add,map_mul,map_smul,map_sub,map_ofNat,smul_eq_mul]
    ring
  · change avg ((1/4:ℝ) • _) = 0
    rw [map_smul,map_add,map_sub,show (3:R)*r = r + r + r by ring,map_add,map_add,
      hr,map_smul,avg_one]
    simp
  have e : f + g + g = r + (avg T/3) • (1:R) := by
    apply eval_ext
    intro x
    simp only [f,g,map_add,map_mul,map_smul,map_sub,map_ofNat,smul_eq_mul,map_one]
    ring
  rw [e,map_add,map_smul,lap_one,smul_zero,add_zero]

theorem div_mean (V : Vec R) : avg (chart.div V) = 0 := by
  simp only [Electric.Chart.div,map_sum,stokes,Finset.sum_const_zero]

theorem div_lap (X : Vec R) :
    lap (chart.div X) = chart.div (fun j => lap (X j)) := by
  simp only [Electric.Chart.div,map_sum,lap_d]

theorem vector_aux (V : Vec R) (hm : ∀ j, avg (V j) = 0) (f g : R)
    (hg : avg g = 0) (he : lap (f+g+g) = chart.div V) :
    ∃ X : Vec R, (∀ j, avg (X j) = 0) ∧ chart.div X = g ∧
      ∀ j, lap (X j) = V j - chart.d j (f+g) := by
  let X : Vec R := fun j => poisson (V j - chart.d j (f+g))
  have hx (j : I) : lap (X j) = V j - chart.d j (f+g) :=
    lap_solve (by rw [map_sub,hm,stokes,sub_zero])
  refine ⟨X, fun _ => poisson_mean _, ?_, hx⟩
  apply lap_unique ((div_mean X).trans hg.symm)
  rw [div_lap,funext hx]
  have e : chart.div (fun j => V j - chart.d j (f+g)) = chart.div V - lap (f+g) := by
    simp only [Electric.Chart.div,map_sub,Finset.sum_sub_distrib,lap_apply]
  rw [e,← he,map_add,add_sub_cancel_left]

theorem trace_flat (f : R) (X : Vec R) :
    pair delta (flatGauge f X) = 3*f + 2*chart.div X := by
  rw [flatGauge,pair_add,pair_mul,LatticeChart.delta_trace,trace_strain,mul_comm f]

theorem div_flat (f : R) (X : Vec R) (j : I) :
    divT chart (flatGauge f X) j = lap (X j) + chart.d j (f + chart.div X) := by
  have h : divT chart (f • (delta : Tensor R)) j = chart.d j f := by
    simp [divT,delta,apply_ite]
  rw [flatGauge,div_add,Pi.add_apply,h]
  have e : divT chart (strain X) j = lap (X j) + chart.d j (chart.div X) := by
    simp only [divT,strain_entry,map_add,Finset.sum_add_distrib,lap_apply,Electric.Chart.div,map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => chart.commute i j _
  rw [e,map_add]
  abel

theorem trace_div (T : R) (V : Vec R) (hm : ∀ j, avg (V j) = 0) :
    ∃ (f : R) (X : Vec R), (∀ j, avg (X j) = 0) ∧
      pair delta (flatGauge f X) = T ∧ divT chart (flatGauge f X) = V := by
  obtain ⟨f,g,ht,hg,he⟩ := scalar_aux T _ (poisson_mean (chart.div V))
  obtain ⟨X,hm',hd,hx⟩ := vector_aux V hm f g hg (he.trans (lap_solve (div_mean _)))
  refine ⟨f,X,hm',by rw [trace_flat,hd,ht],?_⟩
  funext j
  rw [div_flat,hd,hx,sub_add_cancel]

#print axioms scalar_aux
#print axioms vector_aux
#print axioms trace_div
end ADM.Quantum.TorusAtlas.Complementary
