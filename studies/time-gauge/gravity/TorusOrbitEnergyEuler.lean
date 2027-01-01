import TorusOrbitEnergyAdjoint

/-! # Dyadic curvature, momentum and Hamiltonian force

The local Euler identities are those of TorusRateAdjoint. Here both the
readout and its formal adjoint propagate a quantitative dyadic remainder. -/
noncomputable section
namespace ADM.Quantum.Osgood
open TorusSpace Wheeler Filter Set
open TorusAtlas.Local (adj adj_sum adj_mul adj_d adj_constant adj_coordinate adj_root volume_gradient)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {b a : ℝ} {z : ChartState → Q} {u v : ChartState → R} {f g : ChartState → L}

section
def TensorJetRegular (b a : ℝ) (z : ChartState → Q) (A : ChartState → Tensor L) : Prop :=
  ∀ i j, JetRegular b a z (fun s => A s i j)

variable {A B : ChartState → Tensor L}

theorem TensorJetRegular.pair (hA : TensorJetRegular b a z A) (hB : TensorJetRegular b a z B) :
    JetRegular b a z (fun s => ADM.pair (A s) (B s)) := by
  unfold ADM.pair
  apply JetRegular.sum
  intro i
  apply JetRegular.sum
  intro j
  exact (hA i j).mul (hB i j)

theorem TensorJetRegular.both (hA : TensorJetRegular b a z A) (hB : TensorJetRegular b a z B) :
    TensorJetRegular b a z (fun s => ADM.both (A s) (B s)) := by
  intro i j
  unfold ADM.both
  apply JetRegular.sum
  intro k
  apply (hA i k).mul
  apply JetRegular.sum
  intro l
  exact (hA j l).mul (hB k l)
end

section
theorem dyadic_connection
    (hq : ∀ i j, JetRegular b a z (fun _ => metric.q i j))
    (hb : ∀ i j, JetRegular b a z (fun _ => metric.b i j)) (i j k : I) :
    JetRegular b a z (fun _ => metric.G i j k) := by
  change JetRegular _ _ _ (fun _ => levi region.space metric.q metric.b i j k)
  unfold levi
  apply JetRegular.sum
  intro l
  exact (hb i l).mul ((JetRegular.real (1/2)).mul
    ((((hq l k).d j).add ((hq l j).d k)).sub ((hq j k).d l)))

theorem dyadic_trace_regular
    (hg : ∀ i j k, JetRegular b a z (fun _ => metric.G i j k)) (k : I) :
    JetRegular b a z (fun _ => trace metric.G k) := by
  unfold trace diag
  apply JetRegular.sum
  intro i
  exact hg i k i
end

section
theorem dyadic_ricci_regular
    (hg : ∀ i j k, JetRegular b a z (fun _ => metric.G i j k)) :
    TensorJetRegular b a z (fun _ => ricci region.space metric.G) := by
  intro i j
  simp only [ricci,Pi.sub_apply,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply JetRegular.sub _ ((dyadic_trace_regular hg j).d i)
  apply JetRegular.sum
  intro k
  apply JetRegular.sub (((hg k i j).d k).add ((dyadic_trace_regular hg k).mul (hg k i j)))
  unfold act
  apply JetRegular.sum
  intro l
  exact (hg k i l).mul (hg l k j)
end

section
open TorusModuli.Hamilton.Force (physical drag)

theorem dyadic_physical_regular (c : ℝ) {P : ChartState → Tensor R}
    (hp : ∀ i j, TaylorJet b a (fun s => P s i j))
    (hv : JetRegular b a z (fun _ => metric.v))
    (hb : TensorJetRegular b a z (fun _ => metric.b)) :
    TensorJetRegular b a z (fun s => physical c (P s)) := by
  intro i j
  simp only [physical,volume_gradient]
  exact ((((JetRegular.real (1/2)).mul hv).mul (hb i j)).smul c).add
    (JetRegular.constant (hp i j))

theorem dyadic_drag_regular {X : ChartState → Vec R}
    (hx : ∀ i, TaylorJet b a (fun s => X s i))
    (hq : TensorJetRegular b a z (fun _ => metric.q)) :
    TensorJetRegular b a z (fun s => drag (X s)) := by
  intro i j
  unfold drag lie
  apply JetRegular.sum
  intro k
  have h := JetRegular.constant (z:=z) (hx k)
  exact ((h.mul ((hq i j).d k)).add ((hq k j).mul (h.d i))).add ((hq i k).mul (h.d j))
end

section
open TorusModuli.Hamilton.Force (physical localState)

theorem dyadic_energy_regular {P : ChartState → Tensor R} (hp : ∀ s, Sym (P s)) (c : ℝ) (p : Coupling)
    (hq : TensorJetRegular b a z (fun _ => metric.q))
    (hb : TensorJetRegular b a z (fun _ => metric.b))
    (hw : JetRegular b a z (fun _ => metric.w))
    (hv : JetRegular b a z (fun _ => metric.v))
    (hπ : TensorJetRegular b a z (fun s => physical c (P s))) :
    JetRegular b a z (fun s => metric.energy (localState c (P s) (hp s)) p) := by
  have hk := (hπ.pair (hq.both hπ)).sub ((JetRegular.real p.lam).mul ((hq.pair hπ).pow 2))
  have hr := hb.pair (dyadic_ricci_regular (dyadic_connection hq hb))
  have hφ : TensorJetRegular b a z (fun _ => outer (grad region.space (0:L))
      (grad region.space (0:L))) :=
    fun i j => (JetRegular.zero.d i).mul (JetRegular.zero.d j)
  exact ((hw.mul hk).add
    (hv.mul (((JetRegular.two.mul (JetRegular.real p.Λ)).add JetRegular.zero).sub hr))).add
    ((JetRegular.real (1/2)).mul ((((JetRegular.real p.A).mul hw).mul (JetRegular.zero.pow 2)).add
      (((JetRegular.real p.B).mul hv).mul (hb.pair hφ))))
end

section
theorem dyadic_momentum (c : ℝ) {P : ChartState → Tensor R} (hs : ∀ s, Sym (P s))
    {N : ChartState → R} {X : ChartState → Vec R}
    (hq : ∀ i j, TaylorJet b a (fun s => (Quantum.g (z s)).q i j))
    (hw : TaylorJet b a (fun s => (Quantum.g (z s)).w))
    (hp : ∀ i j, TaylorJet b a (fun s => P s i j))
    (hn : TaylorJet b a N) (hx : ∀ i, TaylorJet b a (fun s => X s i)) (i j : I) :
    TaylorJet b a (fun s => TorusModuli.Hamilton.momentumRate c (z s) (P s)
      (hs s) (N s) (X s) i j) := by
  have h : TensorJetRegular b a z (fun _ => metric.q) := fun k l => dyadic_coordinate k l (hq k l)
  obtain ⟨hw',hv⟩ := dyadic_volume (dyadic_det_regular h) hw
  have hb := dyadic_inverse_regular h hw'
  have hπ := dyadic_physical_regular c hp hv hb
  have he := dyadic_energy_regular hs c (minimal (3*c^2/16)) h hb hw' hv hπ
  have hd := ((JetRegular.constant hn).mul he).add (hπ.pair (dyadic_drag_regular hx h))
  exact (hd.momentum (some (i,j))).neg
end

#print axioms dyadic_connection
#print axioms dyadic_energy_regular
#print axioms dyadic_momentum
end ADM.Quantum.Osgood
