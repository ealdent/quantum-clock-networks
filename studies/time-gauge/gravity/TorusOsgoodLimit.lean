import TorusOsgoodUniform

/-! # Removing the spatial approximation first and then taking the state limit -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

variable {r t : ℝ} {Y G : ℝ → ℝ}

theorem Balance.weaken (h : Balance T r Y G) (e : r ≤ x) : Balance T x Y G :=
  ⟨h.1,fun s hs => (h.2 s hs).trans e⟩

/-- At exact zero accumulated error and initial value, comparison is unique. -/
theorem exact_zero (hD : 0 < D) (hc : 0 ≤ C)
    (h : Balance T 0 Y G) (hp : Transport D C T Y G) (hy : Y 0 = 0)
    (ht : |t| ≤ T) : Y t = 0 := by
  have e : bound D C T (Y 0 + 0) = 0 := by rw [hy,zero_add,bound_zero]
  exact le_antisymm ((uniform hD hc le_rfl h hp (by rw [e]; positivity) ht).trans_eq e)
    (hp _ ht).1

variable {ι : Type*} {L : Filter ι} {E J : ι → ℝ → ℝ}

/-- Uniform on the two-sided time interval, with an arbitrary filter of
input packets or parameters. -/
def UniformZero (L : Filter ι) (T : ℝ) (E : ι → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in L, ∀ t, |t| ≤ T → |E j t| < ε

def VanishingBalance (L : Filter ι) (T : ℝ) (E J : ι → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in L, Balance T ε (E j) (J j)

theorem vanishing_rate {r : ι → ℝ} (hr : Tendsto r L (𝓝 0))
    (h : ∀ᶠ j in L, Balance T (r j) (E j) (J j)) : VanishingBalance L T E J := by
  intro ε he
  filter_upwards [h,hr.eventually (gt_mem_nhds he)] with j hj hj'
  exact hj.weaken (le_of_lt hj')

/-- At each fixed inner test cutoff n the full observable has error bounded
by an approximation error plus a multiple of ℏ. No bound on the growth
of these multiples in n and no simultaneous cutoff schedule are needed. -/
theorem remove_cutoff {κ : Type*} {l : Filter κ} [NeBot l]
    {e b : κ → ℝ} {hbar : ι → ℝ} (he : Tendsto e l (𝓝 0))
    (hh : Tendsto hbar L (𝓝 0))
    (h : ∀ n, ∀ᶠ j in L, Balance T (e n + b n*T*hbar j) (E j) (J j)) :
    VanishingBalance L T E J := by
  intro ε hε
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  have ht : Tendsto (fun j => e n + b n*T*hbar j) L (𝓝 (e n)) := by
    simpa only [mul_zero,add_zero] using (hh.const_mul (b n*T)).const_add (e n)
  filter_upwards [h n,ht.eventually (gt_mem_nhds hn)] with j hj hj'
  exact hj.weaken (le_of_lt hj')

theorem propagate (hD : 0 < D) (hc : 0 ≤ C)
    (hy : Tendsto (fun j => E j 0) L (𝓝 0))
    (h : VanishingBalance L T E J)
    (hp : ∀ᶠ j in L, Transport D C T (E j) (J j)) :
    UniformZero L T E := by
  intro ε hε
  have hv : 0 < min ε (D/exp 1) := lt_min hε (by positivity)
  have hl : Tendsto (bound D C T) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (bound_near_zero D C T).mono_left nhdsWithin_le_nhds
  obtain ⟨a,ha,hs⟩ := (eventually_mem_nhdsWithin.and (hl.eventually (gt_mem_nhds hv))).exists
  have ha' : 0 < a := ha
  have hs' : bound D C T a < min ε (D/exp 1) := hs
  filter_upwards [hp,h (a/2) (half_pos ha'),hy.eventually (gt_mem_nhds (half_pos ha'))]
    with j hj hb hm t ht
  have h0 := (hj 0 (by rw [abs_zero]; exact (abs_nonneg t).trans ht)).1
  have he := bound_mono hD C T (add_nonneg h0 (half_pos ha').le)
    (show E j 0 + a/2 ≤ a by change E j 0 < a/2 at hm; linarith)
  have hlt := he.trans_lt hs'
  rw [abs_of_nonneg (hj t ht).1]
  exact (uniform hD hc (half_pos ha').le hb hj (lt_min_iff.mp hlt).2 ht).trans_lt
    (lt_min_iff.mp hlt).1

#print axioms exact_zero
#print axioms remove_cutoff
#print axioms propagate
end ADM.Quantum.Osgood
