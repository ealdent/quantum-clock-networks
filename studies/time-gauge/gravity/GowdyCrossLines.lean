import GowdyCrossForce

/-! # Exact integration of an inhomogeneous transport equation on a closed strip -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}
open MeasureTheory
open scoped Interval
variable {f : Profile}

/-- Constant extension in time is used solely in integrands outside the strip. -/
def cut (l r b : ℝ) := max l (min b r)

theorem cut_mem (hlr : l ≤ r) (b : ℝ) : cut l r b ∈ Icc l r :=
  ⟨le_max_left _ _,max_le hlr (min_le_right _ _)⟩

theorem cut_eq {b : ℝ} (hb : b ∈ Icc l r) : cut l r b = b := by
  rw [cut,min_eq_left hb.2,max_eq_right hb.1]

def ray (i : Face) (p : ℝ × ℝ) (b : ℝ) := p.2 + speed i.1*(b-p.1)

def sample (l r : ℝ) (u : Bundle) (i : Face) (p : ℝ × ℝ) (b : ℝ) :=
  u i (cut l r b,ray i p b)

def solveLine (l r s : ℝ) (f : Profile) (u : Bundle) : Bundle :=
  fun i p => f i (ray i p s) + ∫ b in s..p.1, sample l r u i p b

theorem sample_joint (hu : OnStrip u l r) (hlr : l ≤ r) (i : Face) :
    Continuous (Function.uncurry (sample l r u i)) :=
  (hu.cont i).comp_continuous
    (show Continuous (fun z : (ℝ × ℝ) × ℝ => (cut l r z.2,ray i z.1 z.2)) by
      unfold cut ray
      fun_prop)
    (fun _ => ⟨cut_mem hlr _,mem_univ _⟩)

theorem sample_cont (hu : OnStrip u l r) (hlr : l ≤ r) (i : Face) (p : ℝ × ℝ) :
    Continuous (sample l r u i p) :=
  (sample_joint hu hlr i).comp (continuous_const.prodMk continuous_id)

theorem solveLine_cont (hf : Initial f) (hu : OnStrip u l r) (hlr : l ≤ r) (i : Face) :
    Continuous (solveLine l r s f u i) :=
  ((hf.1 i).comp (show Continuous (fun p => ray i p s) by unfold ray; fun_prop)).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := s) (sample_joint hu hlr i) continuous_fst)

theorem solveLine_strip (hf : Initial f) (hu : OnStrip u l r) (hlr : l ≤ r) :
    OnStrip (solveLine l r s f u) l r where
  cont i := (solveLine_cont hf hu hlr i).continuousOn
  periodic i t _ x := by
    have hr (b : ℝ) : ray i (t,x+2*π) b = ray i (t,x) b+2*π := by unfold ray; ring
    have hs (b : ℝ) : sample l r u i (t,x+2*π) b = sample l r u i (t,x) b := by
      unfold sample
      rw [hr,periodic_at hu i (cut_mem hlr b)]
    simp only [solveLine,hr,hf.2 i _,hs]

theorem solveLine_starts (f : Profile) (u : Bundle) :
    Starts (solveLine l r s f u) s f := by
  intro i x
  simp [solveLine,ray]

theorem solveLine_along (f : Profile) (hu : OnStrip u l r) :
    Along (solveLine l r s f u) u l r := by
  intro i t x ht
  have h := sample_cont hu (ht.1.trans ht.2) i (t,x)
  have hd := (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable s t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add
      (f i (ray i (t,x) s))
  have hr (a b : ℝ) : ray i (a,x+speed i.1*(a-t)) b = ray i (t,x) b := by
    unfold ray
    ring
  have he : sample l r u i (t,x) t = u i (t,x) := by simp [sample,ray,cut_eq ht]
  rw [he] at hd
  refine HasDerivAt.hasDerivWithinAt (hd.congr_of_eventuallyEq (Eventually.of_forall ?_))
  intro a
  simp only [solveLine,sample,hr]

#print axioms cut_mem
#print axioms cut_eq
#print axioms sample_joint
#print axioms sample_cont
#print axioms solveLine_cont
#print axioms solveLine_strip
#print axioms solveLine_starts
#print axioms solveLine_along

end ADM.Gowdy.Cross.Char
