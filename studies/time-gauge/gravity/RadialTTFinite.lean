import RadialTTGrowth

/-! # The physical solution space with one finite Euclidean action condition -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

open Flow
variable {c : ℝ} {F : ℂ → ℂ}

def Finite (k a : ℝ) (F : ℂ → ℂ) :=
  ∃ L M : ℝ, Tendsto (action k a (part Complex.reCLM F)) atTop (𝓝 L) ∧
    Tendsto (action k a (part Complex.imCLM F)) atTop (𝓝 M)

theorem for_profile (hk : 0 < k) (ha : 0 < a) : Finite k a (profile k) := by
  have p (u : ℂ →L[ℝ] ℝ) : part u (profile k) = fun r => u 1 * U k r := by
    funext r
    rw [part,on_real,show (U k r:ℂ) = U k r • (1:ℂ) by rw [Complex.real_smul,mul_one],
      map_smul,smul_eq_mul,mul_comm]
  unfold Finite
  rw [p,p]
  exact ⟨_,_,energy_of_profile hk ha _,energy_of_profile hk ha _⟩

/-- One positive frequency at any cutoff. No boundary ansatz for the real-time
trajectory, and no hypothesis on the relative data of distinct frequencies. -/
theorem finite_iff (hc : c ≠ 0) (hk : 0 < k) (ha : 0 < a)
    (h : AnalyticOnNhd ℂ F univ) (d : Canonical c k F) :
    F 0 = 1 ∧ Finite k a F ↔ F = profile k := by
  constructor
  · rintro ⟨b,L,M,hr,hi⟩
    have e (u : ℂ →L[ℝ] ℝ) (C : ℝ) (hu : Tendsto (action k a (part u F)) atTop (𝓝 C)) :
        Dirichlet k (u 1) (part u F) := by
      have q := euclidean u hc h d
      refine ⟨q,regular_of_action hk ha q.smooth hu,?_⟩
      simpa only [part,Complex.ofReal_zero,b] using
        (part_rate u h 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply (extension_iff hk).mp
    refine ⟨h,U k,unit_dirichlet hk,fun r hr' => ?_⟩
    apply Complex.ext
    · simpa only [part,Complex.reCLM_apply,Complex.one_re,one_mul,Complex.ofReal_re] using
        unique hk (e Complex.reCLM L hr) r hr'
    · simpa only [part,Complex.imCLM_apply,Complex.one_im,zero_mul,Complex.ofReal_im] using
        unique hk (e Complex.imCLM M hi) r hr'
  · rintro rfl
    exact ⟨by simp [profile],for_profile hk ha⟩

theorem History.selection {x p : ℝ → ℂ} (hc : c ≠ 0) (hk : 0 < k)
    (ha : 0 < a) (h : History c k x p) :
    (∃ G, Represents c x p G ∧ G 0 = 1 ∧ Finite k a G) ↔
      x = X c k ∧ p = P c k := by
  constructor
  · rintro ⟨G,g,b,f⟩
    have e := (finite_iff hc hk ha g.entire (g.canonical h)).mp ⟨b,f⟩
    subst G
    exact ⟨funext g.x_eq,funext g.p_eq⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨profile k,⟨analytic k,fun _ => rfl,fun _ => rfl⟩,by simp [profile],for_profile hk ha⟩

#print axioms for_profile
#print axioms finite_iff
#print axioms History.selection

end ADM.Quantum.HJ.RadialTT
