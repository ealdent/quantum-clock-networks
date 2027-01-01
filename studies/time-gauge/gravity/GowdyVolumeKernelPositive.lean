import GowdyVolumeKernelCompact
import GowdyVolumeKol

/-! # Preservation of the two positive forms -/
noncomputable section
namespace ADM.Gowdy.VolumeKernel
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeProp VolumeGraph VolumeSharp VolumeGram
open scoped InnerProductSpace ComplexConjugate
variable {D h a b s p q : ℝ}

open VolumeKol
variable {s : ℕ → ℝ} {G : ℕ → Kernel} {g : Kernel}

structure Finite (D s : ℝ) (g : Kernel) : Prop where
  bounded : ∀ x, ‖flat g x‖ ≤ 1
  modulus : ∀ x y, ‖flat g (crop s x) - flat g (crop s y)‖ ≤ variation D x y
  initial : ∀ p q, g 0 p q = 1
  diag : ∀ t p, g t p p = 1
  hermitian : ∀ t p q, conj (g t q p) = g t p q
  positive : ∀ t F w, 0 ≤ form F w (g t)
  current : ∀ {h a b : ℝ}, 0 ≤ h → a ≤ b → b ≤ h → ∀ F : Finset ℝ,
    (∀ p ∈ F, -(s/2) ≤ p) → ∀ w, 0 ≤ form F w (divided (ceiling D h) a b g)

structure Admissible (D : ℝ) (g : Kernel) : Prop where
  modulus : ∀ x y, ‖flat g x - flat g y‖ ≤ variation D x y
  initial : ∀ p q, g 0 p q = 1
  normalized : ∀ t, Normalized (g t)
  current : ∀ {h a b : ℝ}, 0 ≤ h → a ≤ b → b ≤ h → ∀ F w,
    0 ≤ form F w (divided (ceiling D h) a b g)

theorem continuous_flat (hm : ∀ x y, ‖flat g x - flat g y‖ ≤ variation D x y) :
    Continuous (flat g) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hl := (variation_cont D x).tendsto x
  rw [variation_self] at hl
  filter_upwards [hl.eventually_lt_const hε] with y hy
  rw [dist_comm,dist_eq_norm]
  exact (hm x y).trans_lt hy

theorem Converges.sum (hc : Converges G g) (t : ℝ) (F : Finset ℝ) (w : ℝ → ℂ) :
    Tendsto (fun n => form F w (G n t)) atTop (𝓝 (form F w (g t))) := by
  unfold form
  apply Complex.continuous_re.continuousAt.tendsto.comp
  exact tendsto_finset_sum F fun p _ => tendsto_finset_sum F fun q _ =>
    tendsto_const_nhds.mul (hc.point t p q)

theorem Converges.admissible (hc : Converges G g) (hs : Tendsto s atTop atTop)
    (hf : ∀ n, Finite D (s n) (G n))
    (hm : ∀ x y, ‖flat g x - flat g y‖ ≤ variation D x y) :
    Admissible D g := by
  refine ⟨hm,fun p q => tendsto_nhds_unique (hc.point 0 p q)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hf n).initial p q).symm)),
    fun t => ?_,?_⟩
  · refine ⟨fun p => tendsto_nhds_unique (hc.point t p p)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hf n).diag t p).symm)),
      fun p q => ?_,?_,fun F w => ge_of_tendsto (hc.sum t F w)
        (Eventually.of_forall fun n => (hf n).positive t F w)⟩
    · have hz : Tendsto (fun n => conj (G n t q p)) atTop (𝓝 (conj (g t q p))) :=
        (hc.point t q p).star
      exact tendsto_nhds_unique (hz.congr' (Eventually.of_forall fun n =>
        (hf n).hermitian t p q)) (hc.point t p q)
    · exact (continuous_flat hm).comp (continuous_const.prodMk continuous_id)
  · intro h a b hh hab hb F w
    apply divided_closed (G := G) (f := atTop)
      (fun p _ q _ => hc.point a p q) (fun p _ q _ => hc.point b p q)
    have he : ∀ᶠ n in atTop, ∀ p ∈ F, -(s n/2) ≤ p := by
      refine (eventually_all_finset F).mpr fun p _ => ?_
      filter_upwards [hs.eventually (eventually_ge_atTop (-2*p))] with n hn
      linarith
    exact he.mono fun n hn => (hf n).current hh hab hb F hn w

theorem extract (hs : Tendsto s atTop atTop)
    (hf : ∀ n, Finite D (s n) (G n)) :
    ∃ (φ : ℕ → ℕ) (g : Kernel), StrictMono φ ∧ Converges (G ∘ φ) g ∧ Admissible D g := by
  obtain ⟨φ,g,hφ,hc,hm⟩ := extraction hs (fun n => (hf n).bounded) (fun n => (hf n).modulus)
  exact ⟨φ,g,hφ,hc,hc.admissible (hs.comp hφ.tendsto_atTop) (fun n => hf (φ n)) hm⟩

#print axioms Finite
#print axioms Admissible
#print axioms continuous_flat
#print axioms Converges.sum
#print axioms Converges.admissible
#print axioms extract

end ADM.Gowdy.VolumeKernel
