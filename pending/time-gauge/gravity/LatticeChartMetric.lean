import LatticeChartLimit

/-! # A common region of positive metrics for all independent perturbations -/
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

/-- Finite sums in the parameter box with a single harmonic on each term. -/
inductive Modes : Family E → Prop
  | trig {a : R} (h : Trig a) : Modes (fun _ => a)
  | wave (l : E →L[ℝ] ℝ) {a : R} (h : Trig a) : Modes (fun s => Real.sin (l s) • a)
  | add {a b : Family E} (ha : Modes a) (hb : Modes b) : Modes (fun s => a s + b s)

theorem Modes.d {f : Family E} (h : Modes f) (i : I) : Modes (fun s => chart.d i (f s)) := by
  induction h with
  | trig h => exact .trig (h.d i)
  | wave l h => simp only [Derivation.map_smul]; exact .wave l (h.d i)
  | add _ _ ha hb => simp only [map_add]; exact .add ha hb

theorem Modes.cost {f : Family E} (h : Modes f) : ∃ r, Cost f r := by
  induction h with
  | trig h => exact Cost.fixed h
  | wave l h =>
    obtain ⟨_,k⟩ := Cost.fixed (E:=E) h
    exact ⟨_,(Cost.sine l).times k⟩
  | add _ _ ha hb =>
    obtain ⟨_,i⟩ := ha
    obtain ⟨_,j⟩ := hb
    exact ⟨_,i.add j⟩

theorem Modes.param {f : Family E} (h : Modes f) : Tame (fun t s => t • f s) := by
  obtain ⟨_,i⟩ := h.cost
  exact Tame.param (Tame.const i).bound

structure Shape (h : Mat E) : Prop where
  tt : ∀ s, Transverse (h s)
  modes : ∀ i j, Modes (fun s => h s i j)

def base (h : Mat E) (t : ℝ) (s : E) := path (h s) t
def affine (h : Mat E) (t : ℝ) (s : E) : Tensor R := delta + t • h s

variable {h : Mat E}

theorem Shape.entry (hh : Shape h) (i j : I) : Tame (fun t s => affine h t s i j) := by
  have hd : Trig (delta i j : R) := by
    unfold delta
    split
    · exact .one
    · exact .zero
  exact (Tame.fixed hd).add (hh.modes i j).param

theorem Shape.minor (hh : Shape h) : Tame (fun t s => minor₂ (affine h t s)) :=
  ((hh.entry 0 0).mul (hh.entry 1 1)).sub ((hh.entry 0 1).mul (hh.entry 1 0))

theorem Shape.det (hh : Shape h) : Tame (fun t s => ADM.det (affine h t s)) := by
  have hq := hh.entry
  unfold ADM.det
  exact (((hq 0 0).mul (((hq 1 1).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 1)))).sub
    ((hq 0 1).mul (((hq 1 0).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 0))))).add
    ((hq 0 2).mul (((hq 1 0).mul (hq 2 1)).sub ((hq 1 1).mul (hq 2 0))))

theorem Tame.positive {F : ℝ → Family E} (hf : Tame F) (h : ∀ s, F 0 s = 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s x, 0 < eval x (F t s) := by
  filter_upwards [hf.diff (1/2) (by norm_num)] with t ht
  intro s x
  have e := (abs_le.mp (ht.eval s x)).1
  rw [Pi.sub_apply,map_sub,h,map_one] at e
  linarith

theorem Shape.admissible (hh : Shape h) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ s, Admissible (affine h t s) := by
  filter_upwards [(hh.entry 0 0).positive (by simp [affine,delta]),
    hh.minor.positive (by simp [affine,minor₂,delta]),
    hh.det.positive (by simp [affine,ADM.det,delta])] with t h₁ h₂ h₃
  intro s
  refine ⟨?_,h₁ s,h₂ s,h₃ s⟩
  intro i j
  simp only [affine,Pi.add_apply,Pi.smul_apply,(hh.tt s).sym i j]
  simp [delta,eq_comm]

theorem Shape.metric (hh : Shape h) :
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

theorem Shape.q (hh : Shape h) (i j : I) :
    Tame (fun t s => (g (base h t s)).q i j) := by
  apply (hh.entry i j).congr
  filter_upwards [hh.metric] with t ht
  exact funext fun s => (congrFun (congrFun (ht s) i) j).symm

#print axioms Shape.metric
#print axioms Shape.q
end ADM.Quantum.LatticeChart
