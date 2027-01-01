import TorusOrbitEnergyTaylorRing

/-! # Spatial Euler calculus for dyadic jets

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
structure JetRegular (b a : ℝ) (z : ChartState → Q) (f : ChartState → L) : Prop where
  read : TaylorJet b a (fun s => region.read (z s) (f s))
  adjoint : ∀ ⦃w : ChartState → R⦄, TaylorJet b a w → ∀ j, TaylorJet b a (fun s => adj (z s) (f s) (w s) j)
end

section
theorem JetRegular.add (hf : JetRegular b a z f) (hg : JetRegular b a z g) :
    JetRegular b a z (fun s => f s + g s) := by
  constructor
  · simp only [map_add]
    exact hf.read.add hg.read
  intro w hw j
  simp only [adj_sum,Pi.add_apply]
  exact (hf.adjoint hw j).add (hg.adjoint hw j)

theorem JetRegular.mul (hf : JetRegular b a z f) (hg : JetRegular b a z g) :
    JetRegular b a z (fun s => f s * g s) := by
  constructor
  · simp only [map_mul]
    exact hf.read.mul hg.read
  intro w hw j
  simp only [adj_mul,Pi.add_apply]
  exact (hf.adjoint (hw.mul hg.read) j).add (hg.adjoint (hw.mul hf.read) j)

theorem JetRegular.d (hf : JetRegular b a z f) (i : I) :
    JetRegular b a z (fun s => region.space.d i (f s)) := by
  constructor
  · simp only [Region.read_space]
    exact hf.read.d i
  intro w hw j
  simp only [adj_d]
  exact hf.adjoint (hw.d i).neg j

theorem JetRegular.constant (hu : TaylorJet b a u) :
    JetRegular b a z (fun s => region.constant (u s)) := by
  constructor
  · simpa only [Region.read_const] using hu
  intro w _ j
  simp only [adj_constant,Pi.zero_apply]
  exact TaylorJet.zero

theorem JetRegular.momentum (hf : JetRegular b a z f) (j : J) :
    TaylorJet b a (fun s => region.mom (z s) (f s) j) := by
  simpa only [adj,map_one,one_mul] using hf.adjoint TaylorJet.one j
end

section
theorem JetRegular.zero : JetRegular b a z (fun _ => (0:L)) := by
  simpa only [map_zero] using (JetRegular.constant (z:=z) (b:=b) (a:=a) TaylorJet.zero)

theorem JetRegular.one : JetRegular b a z (fun _ => (1:L)) := by
  simpa only [map_one] using (JetRegular.constant (z:=z) (b:=b) (a:=a) TaylorJet.one)

theorem JetRegular.two : JetRegular b a z (fun _ => (2:L)) := by
  simpa only [one_add_one_eq_two] using
    (JetRegular.one (z:=z) (b:=b) (a:=a)).add JetRegular.one

theorem JetRegular.real (r : ℝ) : JetRegular b a z (fun _ => algebraMap ℝ L r) := by
  simpa only [Algebra.smul_def,mul_one,AlgHom.commutes] using
    (JetRegular.constant (z:=z) (b:=b) (a:=a) (TaylorJet.one.scale r))

theorem JetRegular.smul (hf : JetRegular b a z f) (r : ℝ) : JetRegular b a z (fun s => r • f s) := by
  simp only [Algebra.smul_def]
  exact (JetRegular.real r).mul hf

theorem JetRegular.neg (hf : JetRegular b a z f) : JetRegular b a z (fun s => -f s) := by
  have he (y : L) : (-1:ℝ) • y = -y := by rw [Algebra.smul_def,map_neg,map_one]; ring
  simpa only [he] using hf.smul (-1)

theorem JetRegular.sub (hf : JetRegular b a z f) (hg : JetRegular b a z g) :
    JetRegular b a z (fun s => f s - g s) := by
  have he (x y : L) : x-y = x + -y := by ring
  simp only [he]
  exact hf.add hg.neg

theorem JetRegular.pow (hf : JetRegular b a z f) (n : ℕ) :
    JetRegular b a z (fun s => f s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (JetRegular.one (z:=z) (b:=b) (a:=a))
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem JetRegular.sum {ι : Type} {F : ChartState → ι → L} (S : Finset ι)
    (h : ∀ i, JetRegular b a z (fun s => F s i)) : JetRegular b a z (fun s => ∑ i ∈ S, F s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact JetRegular.zero
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih
end

section
theorem TaylorJet.single (hu : TaylorJet b a u) (i j : J) :
    TaylorJet b a (fun s => (Pi.single i (u s) : J → R) j) := by
  by_cases h : j = i
  · subst j
    simpa using hu
  · simp only [Pi.single_eq_of_ne h]
    exact TaylorJet.zero

theorem dyadic_coordinate (i j : I)
    (hq : TaylorJet b a (fun s => (Quantum.g (z s)).q i j)) :
    JetRegular b a z (fun _ => metric.q i j) := by
  refine ⟨by simpa only [read_q] using hq,?_⟩
  intro w hw k
  change TaylorJet b a (fun s => adj (z s) (region.coordinateField (some (i,j))) (w s) k)
  simp only [adj_coordinate]
  exact ((hw.single _ k).add (hw.single _ (region.flip k))).scale _
end

section
variable (hq : ∀ i j, JetRegular b a z (fun _ => metric.q i j))
include hq

theorem dyadic_det_regular : JetRegular b a z (fun _ => det metric.q) :=
  ((hq 0 0 |>.mul (((hq 1 1).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 1)))).sub
    ((hq 0 1).mul (((hq 1 0).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 0))))).add
    ((hq 0 2).mul (((hq 1 0).mul (hq 2 1)).sub ((hq 1 1).mul (hq 2 0))))

theorem dyadic_cof_regular (i j : I) : JetRegular b a z (fun _ => cof metric.q i j) := by
  fin_cases i <;> fin_cases j <;> simp [cof] <;>
    exact ((hq _ _).mul (hq _ _)).sub ((hq _ _).mul (hq _ _))

theorem dyadic_inverse_regular (hw : JetRegular b a z (fun _ => metric.w)) (i j : I) :
    JetRegular b a z (fun _ => metric.b i j) :=
  (hw.mul hw).mul (dyadic_cof_regular hq i j)
end

section
theorem dyadic_root (h : L) (hh : ∀ y x, 0 < eval x (region.read y h))
    (hf : JetRegular b a z (fun _ => h))
    (hr : TaylorJet b a (fun s => region.read (z s) (region.invRoot h hh))) :
    JetRegular b a z (fun _ => region.invRoot h hh) := by
  refine ⟨hr,?_⟩
  intro w hw j
  simp only [adj_root]
  exact hf.adjoint (hw.mul ((hr.pow 3).scale (-1/2))) j

theorem dyadic_volume (hd : JetRegular b a z (fun _ => det metric.q))
    (hw : TaylorJet b a (fun s => (Quantum.g (z s)).w)) :
    JetRegular b a z (fun _ => metric.w) ∧ JetRegular b a z (fun _ => metric.v) := by
  have he : ∀ y x, 0 < eval x (region.read y (det metric.q)) := by
    intro y x
    rw [read_det]
    exact (admissible y).2.2.2 x
  have hr : TaylorJet b a (fun s => region.read (z s) metric.w) := by
    simpa only [read_w] using hw
  have hm : JetRegular b a z (fun _ => metric.w) := dyadic_root (det metric.q) he hd hr
  exact ⟨hm,hd.mul hm⟩
end

#print axioms JetRegular.momentum
#print axioms dyadic_volume
#print axioms dyadic_inverse_regular
end ADM.Quantum.Osgood
