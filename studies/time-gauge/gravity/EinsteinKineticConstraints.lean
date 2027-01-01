import EinsteinKineticAction

/-! The linear vacuum constraints about the expanding or contracting
flat slice. We check them as local field identities including all
spatial directions, without solving a nonlinear gauge-fixing equation. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

def K (H : ℝ) (h k : Tensor R) (n : ℝ → R) (X : ℝ → Vec R) (t : ℝ) :=
  invLapse n t • E H h k X t

/-- Vacuum Hamiltonian in extrinsic variables, Λ = 3H². -/
def scalarResidual (s H : ℝ) (h k : Tensor R) (n : ℝ → R) (X : ℝ → Vec R) (t : ℝ) :=
  T (Real.exp (-(2*s))) * (g (lift h t)).ric -
    kinetic (K H h k n X t) - T (6*H^2)

/-- Covariant divergence of the mixed tensor minus the trace derivative. -/
def divergence (G : Connection R) (A : Tensor R) (i : I) :=
  (∑ j, chart.d j (A j i)) - chart.d i (diag A) +
    ∑ j, ∑ l, (G j j l * A l i - G l j i * A j l)

def momentumResidual (H : ℝ) (h k : Tensor R) (n : ℝ → R)
    (X : ℝ → Vec R) (i : I) (t : ℝ) :=
  divergence (g (lift h t)).G (K H h k n X t) i

variable {h k : Tensor R} {n : ℝ → R} {n' : R} {X : ℝ → Vec R} {x : Vec R}

theorem K_zero (H : ℝ) (hh : PhysicalTT h) (k : Tensor R) (n : ℝ → R) (X : ℝ → Vec R) :
    K H h k n X 0 = T H • delta := by
  rw [K,invLapse_zero,one_smul,(E_factor H hh k X).self_of_nhds,T_zero,
    mul_zero,zero_smul,add_zero]

theorem K_jet (H : ℝ) (hh : PhysicalTT h) (k : Tensor R)
    (hn : JetVariation n n') (hx : VecJet X x) :
    MatJet (K H h k n X) (half R • k) := by
  have e := (MatJet.const (T H • delta)).add ((tangent_jet hh k hx).time.left (half R))
  have d := e.scale (inverse_jet hn)
  simp only [tangent_zero,zero_add,zero_smul,invLapse_zero,one_smul] at d
  intro i j
  apply (d i j).congr
  filter_upwards [E_factor H hh k X] with t ht
  rw [K,ht,mul_smul]

theorem scalar_linear (s H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k)
    (hn : JetVariation n n') (hx : VecJet X x) :
    scalarResidual s H h k n X 0 = 0 ∧ JetVariation (scalarResidual s H h k n X) 0 := by
  constructor
  · rw [scalarResidual,K_zero H hh,lift_zero,flat_ric,mul_zero,kinetic,
      scale_act,act_scale,delta_act,trace_mul,trace_mul,trace_delta]
    simp only [T,map_mul,map_ofNat,map_pow]
    ring
  · have j := K_jet H hh k hn hx
    have e := (((JetVariation.const (T (Real.exp (-(2*s))))).mul (ric_jet hh)).sub
      ((j.mul j).trace.sub (j.trace.mul j.trace))).sub (JetVariation.const (T (6*H^2)))
    simp only [K_zero H hh,scale_act,act_scale,delta_act,act_delta,trace_add,trace_mul,
      zero_trace hk,mul_zero,zero_mul,zero_add,sub_zero] at e
    unfold scalarResidual
    simpa only [kinetic,pow_two] using e

theorem divergence_constant (G : Connection R) (H : ℝ) (i : I) :
    divergence G (T H • delta) i = 0 := by
  have e (j : I) : chart.d j ((T H • (delta : Tensor R)) j i) = 0 := by
    by_cases a : j = i <;> simp [Pi.smul_apply,delta,a,T,Derivation.map_algebraMap]
  have d : chart.d i (diag (T H • (delta : Tensor R))) = 0 := by
    rw [trace_mul,trace_delta]
    change chart.d i (algebraMap ℝ R H * 3) = 0
    rw [← map_ofNat (algebraMap ℝ R) 3,← map_mul,Derivation.map_algebraMap]
  rw [divergence,d]
  simp only [e,sum_const_zero,sub_zero,zero_add]
  simp [delta,sum_sub_distrib]

theorem divergence_jet {G : ℝ → Connection R} {A : ℝ → Tensor R} {c : Connection R}
    {a : Tensor R} (hg : ∀ i j l, JetVariation (fun t => G t i j l) (c i j l))
    (ha : MatJet A a) (i : I) :
    JetVariation (fun t => divergence (G t) (A t) i)
      (divergence (G 0) a i +
        ∑ j, ∑ l, (c j j l * A 0 l i - c l j i * A 0 j l)) := by
  unfold divergence
  rw [add_assoc]
  apply JetVariation.add
  · apply JetVariation.sub
    · apply jet_sum
      exact fun j => (ha j i).d j
    exact ha.trace.d i
  · simp only [← sum_add_distrib]
    apply jet_sum
    intro j
    apply jet_sum
    intro l
    convert ((hg j j l).mul (ha l i)).sub ((hg l j i).mul (ha j l)) using 1
    ring

theorem momentum_linear (H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k)
    (hn : JetVariation n n') (hx : VecJet X x) (i : I) :
    momentumResidual H h k n X i 0 = 0 ∧ JetVariation (momentumResidual H h k n X i) 0 := by
  constructor
  · rw [momentumResidual,K_zero H hh,divergence_constant]
  · let c : Connection R := fun i j l =>
      region.velocity (flat 0) (metric.G i j l) (pack (h,0))
    have e (i j l : I) : JetVariation (fun t => (g (lift h t)).G i j l) (c i j l) := by
      simpa only [read_G,c,lift] using
        (truncated_jet hh.symm hh.traceFree).local_jet (metric.G i j l)
    have z := divergence_jet (G := fun t => (g (lift h t)).G) e (K_jet H hh k hn hx) i
    have d : divergence 0 (half R • k) i = 0 := by
      have p : ∑ j, chart.d j (k j i) = 0 := congrFun hk.transverse i
      rw [divergence,trace_mul,zero_trace hk,mul_zero,map_zero]
      simp only [Pi.smul_apply,smul_eq_mul,Derivation.leibniz,d_half,zero_mul,mul_zero,
        add_zero,Pi.zero_apply,sub_zero,sum_const_zero]
      simp only [← mul_sum,p,mul_zero]
    have u : (∑ j, ∑ l, (c j j l * (T H • delta) l i - c l j i * (T H • delta) j l)) = 0 := by
      simp [delta,sum_sub_distrib]
    simp only [lift_zero,HJ.origin_connection,K_zero H hh,d,u,zero_add] at z
    exact z

#print axioms K_jet
#print axioms scalar_linear
#print axioms momentum_linear
end ADM.Quantum.EinsteinKinetic
