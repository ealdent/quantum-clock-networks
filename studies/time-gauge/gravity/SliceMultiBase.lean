import SliceSampleGen

/-! # Independent spacetime frames on a common open jet patch -/
noncomputable section
namespace ADM.Slice.Multi
open Pair Sample
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ι : Type*} {S : Finset X} {N M : X → ℝ} {B C : X → X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- No interpolation of the frames is used. -/
def common (F : ι → Frame) : Set Jet := {z | ∀ i, z ∈ (F i).dom}

theorem common_subset (F : ι → Frame) (i : ι) : common F ⊆ (F i).dom :=
  fun _ hz => hz i

variable [Fintype ι]

theorem common_open (F : ι → Frame) : IsOpen (common F) := by
  have he : common F = ⋂ i, (F i).dom := by ext; simp [common]
  rw [he]
  exact isOpen_iInter_of_finite fun i => (F i).isOpen

/-- Restriction changes only admissibility. Each metric, normal and induced
inverse metric is the original one. All restricted domains agree definitionally. -/
def chart (F : ι → Frame) (i : ι) : Frame where
  dom := common F
  isOpen := common_open F
  g := (F i).g
  n := (F i).n
  up := (F i).up
  smooth := (F i).smooth.mono (common_subset F i)
  smoothUp := (F i).smoothUp.mono (common_subset F i)
  sym z hz := (F i).sym z (hz i)
  unit z hz := (F i).unit z (hz i)
  orth z hz := (F i).orth z (hz i)
  pos z hz := (F i).pos z (hz i)
  raise z hz := (F i).raise z (hz i)

variable (F : ι → Frame) (i₀ : ι)

/-- Changing which member names the patch does not change its tests. -/
theorem same (i : ι) : domain (chart F i) S E = domain (chart F i₀) S E := by
  ext Ψ
  change Test (chart F i) S Ψ ↔ Test (chart F i₀) S Ψ
  exact ⟨fun h => ⟨@h.smooth,@h.first⟩,fun h => ⟨@h.smooth,@h.first⟩⟩

theorem move {i : ι} {U : Surface → Surface} (hu : Direction (chart F i) S U) :
    Direction (chart F i₀) S U := ⟨@hu.smooth,@hu.first⟩

theorem point (i : ι) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Direction (chart F i₀) S (deform (F i) N B) :=
  move F i₀ (Direction.deform (chart F i) hn hb)

theorem composite (i : ι) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    Direction (chart F i₀) S (compose (F i) N B M C) :=
  move F i₀ (Direction.compose (chart F i) hn hb hm hc)

def branch (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : ι) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Module.End ℂ ↥(domain (chart F i₀) S E) :=
  generator E h (point F i₀ i hn hb)

theorem branch_bracket (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : ι) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    branch F i₀ E i h hn hb * branch F i₀ E i h hm hc -
      branch F i₀ E i h hm hc * branch F i₀ E i h hn hb =
    (Complex.I * (h:ℂ)) • generator E h (composite F i₀ i hn hb hm hc) :=
  generator_bracket E h (point F i₀ i hn hb) (point F i₀ i hm hc)
    (composite F i₀ i hn hb hm hc)
    (fun _ hg => bracket_germ (f:=chart F i) hg hn hb hm hc)

variable (P : ι → Op E) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

def gen : Module.End ℂ ↥(domain (chart F i₀) S E) :=
  ∑ i, post (chart F i₀) S (P i) * branch F i₀ E i h hn hb

/-- The composed lapse and shift are computed independently at each frame,
including the metric-dependent index raising. -/
def raised : Module.End ℂ ↥(domain (chart F i₀) S E) :=
  ∑ i, post (chart F i₀) S (P i) * ((Complex.I * (h:ℂ)) •
    generator E h (composite F i₀ i hn hb hm hc))

theorem gen_apply (Ψ : ↥(domain (chart F i₀) S E)) :
    gen F i₀ P h hn hb Ψ = ∑ i, post (chart F i₀) S (P i) (branch F i₀ E i h hn hb Ψ) := by
  rw [gen,LinearMap.sum_apply]
  rfl

theorem raised_apply (Ψ : ↥(domain (chart F i₀) S E)) :
    raised F i₀ P h hn hb hm hc Ψ = ∑ i, post (chart F i₀) S (P i) ((Complex.I * (h:ℂ)) •
      generator E h (composite F i₀ i hn hb hm hc) Ψ) := by
  rw [raised,LinearMap.sum_apply]
  rfl

theorem gen_mul_apply (Ψ : ↥(domain (chart F i₀) S E)) :
    (gen F i₀ P h hn hb * gen F i₀ P h hm hc) Ψ =
      ∑ i, ∑ j, post (chart F i₀) S (P i * P j)
        (branch F i₀ E i h hn hb (branch F i₀ E j h hm hc Ψ)) := by
  rw [Module.End.mul_apply,gen_apply,gen_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold branch
  rw [← post_generator]
  rfl

#print axioms common_open
#print axioms chart
#print axioms same
#print axioms branch_bracket
#print axioms gen_mul_apply
end ADM.Slice.Multi
