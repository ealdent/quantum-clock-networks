import EinsteinKineticDet

/-! A dot means physical time at a fixed amplitude t. The TT
configuration h has instantaneous physical velocity k. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

def secondChange (h k : Tensor R) := half R • (act k h + act h k)

def thirdChange (h k : Tensor R) :=
  sixth • (act (act k h + act h k) h + act (act h h) k)

def changeTail (h k : Tensor R) (t : ℝ) := secondChange h k + T t • thirdChange h k

def velocity (h k : Tensor R) (t : ℝ) := T t • (k + T t • changeTail h k t)

/-- Derive the time velocity from h + u k in the same matrix exponential
jet used for the spatial action. Differentiation is in u at zero. -/
theorem velocity_jet (h k : Tensor R) (t : ℝ) :
    MatJet (fun u : ℝ => metricPath (truncated (h + u • k)) t) (velocity h k t) := by
  let A := fun u : ℝ => h + u • k
  have a : MatJet A k := fun _ _ => JetVariation.line _ _
  have b : MatJet (fun u => secondMetric (A u)) (secondChange h k) := by
    simpa only [secondMetric_eq,A,secondChange,zero_smul,add_zero] using (a.mul a).left (half R)
  have c : MatJet (fun u => thirdMetric (A u)) (thirdChange h k) := by
    simpa only [thirdMetric_eq,A,thirdChange,zero_smul,add_zero] using
      ((a.mul a).mul a).left sixth
  have p := (MatJet.const delta).add ((a.add ((b.add (c.left (T t))).left (T t))).left (T t))
  simpa only [A,metricPath,truncated,T_scale,zero_add,velocity,changeTail] using p

/-- At any sufficiently small amplitude, actual admissible configurations
realize the displayed physical derivative. -/
theorem physical_velocity {h : Tensor R} (hh : PhysicalTT h) (k : Tensor R) (hk : Sym k) :
    ∀ᶠ t in 𝓝 (0:ℝ), MatJet (fun u : ℝ => (g (lift (h + u • k) t)).q) (velocity h k t) := by
  filter_upwards [(truncated_jet hh.symm hh.traceFree).admissible_near] with t ht
  let A := fun u : ℝ => metricPath (truncated (h + u • k)) t
  have a : MatJet A (velocity h k t) := velocity_jet h k t
  have z : Admissible (A 0) := by simpa only [A,zero_smul,add_zero] using ht
  have x := (a 0 0).base.positive z.2.1
  have y := (((a 0 0).mul (a 1 1)).sub ((a 0 1).mul (a 1 0))).base.positive z.2.2.1
  have d := (det_jet (q := A) a).base.positive z.2.2.2
  intro i j
  apply (a i j).congr
  filter_upwards [x,y,d] with u hx hy hd
  have ht' : Admissible (A u) := by
    refine ⟨?_,hx,hy,hd⟩
    let B := h + u • k
    have hb : Sym B := by
      intro i j
      simp only [B,Pi.add_apply,Pi.smul_apply,hh.symm i j,hk i j]
    have e : transpose (act B B) = act B B := by rw [transpose_act,sym_transpose hb]
    have e' : transpose (act (act B B) B) = act (act B B) B := by
      rw [transpose_act,sym_transpose hb,e,act_assoc]
    intro l m
    change metricPath (truncated B) t l m = metricPath (truncated B) t m l
    have eq₂ : act B B l m = act B B m l := congrFun (congrFun e m) l
    have eq₃ : act (act B B) B l m = act (act B B) B m l := congrFun (congrFun e' m) l
    simp only [truncated_path,Pi.add_apply,Pi.smul_apply,hb l m,eq₃,eq₂,delta_sym l m]
  change A u i j = (unpack (curve (truncated (h + u • k)) t).val).1 i j
  rw [curve_eq ht',unpack_pack]

def correction (h k : Tensor R) (t : ℝ) :=
  act (g (lift h t)).b (changeTail h k t - act (truncated h t) k)

theorem upper_factor {h : Tensor R} (hh : PhysicalTT h) (k : Tensor R) :
    ∀ᶠ t in 𝓝 (0:ℝ), act (g (lift h t)).b (velocity h k t) =
      T t • (k + T t • correction h k t) := by
  filter_upwards [metric_near hh] with t ht
  have e : k + T t • changeTail h k t =
      act (g (lift h t)).q k + T t • (changeTail h k t - act (truncated h t) k) := by
    rw [ht,add_act,delta_act,scale_act,smul_sub]
    abel
  rw [velocity,act_scale,e,act_add,← act_assoc,(g (lift h t)).inverse,delta_act,act_scale]
  rfl

#print axioms velocity_jet
#print axioms physical_velocity
#print axioms upper_factor
end ADM.Quantum.EinsteinKinetic
