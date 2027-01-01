import LatticeChartBox

/-! # Analytic input profiles with no restriction on their Fourier support

The chart estimates require only a finite cost for each entry and two spatial
derivatives. Transversality is an identity in the smooth torus algebra. -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Free (A : Tensor R) : Prop where
  sym : Sym A
  trace : pair delta A = 0
  div : divT chart A = 0

theorem Free.of_trig {A : Tensor R} (h : Transverse A) : Free A :=
  ⟨h.sym,h.trace,h.div⟩

theorem Free.scale {A : Tensor R} (h : Free A) (a : ℝ) : Free (a • A) :=
  ⟨sym_scale h.sym a,by rw [pair_rate,h.trace,smul_zero],
    by rw [LatticeLift.div_scale,h.div,smul_zero]⟩

theorem Free.add {A B : Tensor R} (h : Free A) (k : Free B) : Free (A+B) :=
  ⟨sym_plus h.sym k.sym,by rw [pair_add,h.trace,k.trace,add_zero],
    by rw [div_add,h.div,k.div,add_zero]⟩

structure Profile (h : Mat E) : Prop where
  tt : ∀ s, Free (h s)
  cost : ∀ i j, ∃ r, Cost (fun s => h s i j) r
  firstCost : ∀ l i j, ∃ r, Cost (fun s => chart.d l (h s i j)) r
  secondCost : ∀ l k i j, ∃ r, Cost (fun s => chart.d k (chart.d l (h s i j))) r

variable {h k : Mat E}

theorem Profile.of_shape (hh : Shape h) : Profile h :=
  ⟨fun s => Free.of_trig (hh.tt s),fun i j => (hh.modes i j).cost,
    fun l i j => ((hh.modes i j).d l).cost,
    fun l k i j => (((hh.modes i j).d l).d k).cost⟩

theorem Profile.add (hh : Profile h) (hk : Profile k) : Profile (h+k) := by
  refine ⟨fun s => (hh.tt s).add (hk.tt s),?_,?_,?_⟩
  · intro i j
    exact ⟨_,(hh.cost i j).choose_spec.add (hk.cost i j).choose_spec⟩
  · intro l i j
    simp only [Pi.add_apply,map_add]
    exact ⟨_,(hh.firstCost l i j).choose_spec.add (hk.firstCost l i j).choose_spec⟩
  · intro l k i j
    simp only [Pi.add_apply,map_add]
    exact ⟨_,(hh.secondCost l k i j).choose_spec.add (hk.secondCost l k i j).choose_spec⟩

theorem Profile.scaled (hh : Profile h) (i j : I) :
    Tame (fun t s => t • h s i j) :=
  Tame.param (Tame.const (hh.cost i j).choose_spec).bound

theorem Profile.d (hh : Profile h) (l i j : I) :
    Tame (fun t s => t • chart.d l (h s i j)) :=
  Tame.param (Tame.const (hh.firstCost l i j).choose_spec).bound

theorem Profile.dd (hh : Profile h) (l k i j : I) :
    Tame (fun t s => t • chart.d k (chart.d l (h s i j))) :=
  Tame.param (Tame.const (hh.secondCost l k i j).choose_spec).bound

theorem Profile.entry (hh : Profile h) (i j : I) : Tame (fun t s => affine h t s i j) := by
  have hd : Trig (delta i j : R) := by
    unfold delta
    split
    · exact .one
    · exact .zero
  exact (Tame.fixed hd).add (hh.scaled i j)

theorem Profile.minor (hh : Profile h) : Tame (fun t s => minor₂ (affine h t s)) :=
  ((hh.entry 0 0).mul (hh.entry 1 1)).sub ((hh.entry 0 1).mul (hh.entry 1 0))

theorem Profile.det (hh : Profile h) : Tame (fun t s => ADM.det (affine h t s)) := by
  have hq := hh.entry
  unfold ADM.det
  exact (((hq 0 0).mul (((hq 1 1).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 1)))).sub
    ((hq 0 1).mul (((hq 1 0).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 0))))).add
    ((hq 0 2).mul (((hq 1 0).mul (hq 2 1)).sub ((hq 1 1).mul (hq 2 0))))

theorem Profile.admissible (hh : Profile h) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s, Admissible (affine h t s) := by
  filter_upwards [(hh.entry 0 0).positive (by simp [affine,delta]),
    hh.minor.positive (by simp [affine,minor₂,delta]),
    hh.det.positive (by simp [affine,ADM.det,delta])] with t h₁ h₂ h₃
  intro s
  refine ⟨?_,h₁ s,h₂ s,h₃ s⟩
  intro i j
  simp only [affine,Pi.add_apply,Pi.smul_apply,(hh.tt s).sym i j]
  simp [delta,eq_comm]

theorem Profile.metric (hh : Profile h) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s, (g (base h t s)).q = affine h t s := by
  filter_upwards [hh.admissible] with t ht
  intro s
  let v : Symbol.Field R := (h s,0)
  have he : (flat 0).val + t • project region.flip (pack v) ∈ region.carrier := by
    rw [project_pack _ (hh.tt s).sym]
    exact ht s
  rw [base,path,Region.move,dif_pos he]
  change (unpack ((flat 0).val + t • project region.flip (pack v))).1 = _
  rw [project_pack _ (hh.tt s).sym]
  rfl

theorem Profile.q (hh : Profile h) (i j : I) :
    Tame (fun t s => (g (base h t s)).q i j) := by
  apply (hh.entry i j).congr
  filter_upwards [hh.metric] with t ht
  exact funext fun s => (congrFun (congrFun (ht s) i) j).symm

#print axioms Profile.metric
#print axioms Profile.q
end ADM.Quantum.LatticeAtlas
