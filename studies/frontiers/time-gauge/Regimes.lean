import Frontiers.time_gauge.extensions.Envelope

/-! Common time with surviving amplitudes, including two boundaries.
The fit in this file may lose individual modes, but cannot lose all of them.
The archival test requires all three amplitudes to survive. -/
namespace SizeRead
open Complex Filter Topology Never
noncomputable section

variable {k q e : ℝ} {u : Triple} {f : ℝ → Triple}

theorem bend_eq (k q e s : ℝ) : bend (phases k q e s) = tie k q e s := by
  norm_num [bend,phases,level,tie,mul_comm e 2]

theorem smooth (k q e : ℝ) : ContinuousOn (tie k q e) (Set.Ici 1) := by
  have near (E : ℝ) : ContinuousOn (phase k q E) (Set.Ici 1) := by
    intro s hs
    exact (phase_deriv (show 0 < s by have := Set.mem_Ici.mp hs;linarith)).continuousAt.continuousWithinAt
  exact ((near _).add (near _)).sub (continuousOn_const.mul (near _))

theorem swings (hk : 0 < k) (he : 0 < e) (q1 : q ≤ 1/3)
    (nz : u 0 ≠ 0) (g : growing k q e u f) :
    swing f ‖fringe (remaining k q e u)‖ := by
  have l := rotated (survives nz) (corrected hk he g)
  simp_rw [bend_eq] at l
  exact oscillates (smooth k q e) (tie_grows hk q1 he) l

theorem constant_limit (hk : 0 < k) (he : 0 < e) (n : q < 0)
    (g : growing k q e u f) :
    Tendsto (fun s => (rotor (phase k q 0 s) * base k q s) • f s)
      atTop (𝓝 (remaining k q e u)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have a := tendsto_pi_nhds.mp (corrected hk he g) i
  by_cases z : level e i = 0
  · simpa only [turnBy,phases,z,Pi.smul_apply,smul_eq_mul,mul_assoc] using a
  have b : remaining k q e u i = 0 := by simp [remaining,ratio,z,n]
  rw [b,tendsto_zero_iff_norm_tendsto_zero] at a ⊢
  simpa only [turnBy,Pi.smul_apply,smul_eq_mul,norm_mul,rotor_unit,one_mul] using a

theorem frozen_fit (hk : 0 < k) (he : 0 < e) (n : q < 0)
    (nz : u 0 ≠ 0) (g : growing k q e u f) : fits f := by
  refine ⟨fun s => rotor (phase k q 0 s) * base k q s,fun _ => 0,remaining k q e u,survives nz,?_⟩
  have id0 (a : Triple) : turnBy (linearPhase 0) a = a := by
    funext i
    simp [turnBy,linearPhase,rotor]
  simp_rw [id0]
  exact constant_limit hk he n g

theorem common_fit (hk : 0 < k) (he : 0 < e) (up : 1/3 < q)
    (nz : ∀ i, u i ≠ 0) (g : growing k q e u f) : fits f := by
  choose c ne l using fun i => Edge.turning (E:=level e i) hk up
    (by unfold level;positivity) (nz i) (f:=fun s => f s i) (g i)
  let h := fun s => base k q s * rotor (phase k q 0 s)
  refine ⟨h,fun s => e * Clock.time k q s,c,active (ne 0),tendsto_pi_nhds.mpr ?_⟩
  intro i
  have a := demodulate (φ:=h) (x:=fun s => f s i)
    (θ:=fun s => level e i * Clock.time k q s) (l i)
  refine a.congr fun s => ?_
  simp only [turnBy,linearPhase,level,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm e (i.val:ℝ),mul_assoc (i.val:ℝ)]

/-- The precise threshold for observing a failure, even if the fit
may discard amplitudes that disappear under common normalization. -/
theorem visible_iff (hk : 0 < k) (he : 0 < e)
    (nz : ∀ i, u i ≠ 0) (g : growing k q e u f) :
    ¬ fits f ↔ 0 ≤ q ∧ q ≤ 1/3 := by
  constructor
  · intro bad
    exact ⟨le_of_not_gt (fun h => bad (frozen_fit hk he h (nz 0) g)),
      le_of_not_gt (fun h => bad (common_fit hk he h nz g))⟩
  · rintro ⟨a,b⟩
    exact separates (swings hk he b (nz 0) g) (positive hk he a nz)

theorem measured_iff (hk : 0 < k) (he : 0 < e)
    (nz : ∀ i, u i ≠ 0) (g : growing k q e u f) :
    (∃ b, Tendsto (fun s => score (f s)) atTop (𝓝 b)) ↔ fits f := by
  refine ⟨?_,predicts⟩
  rintro ⟨b,c⟩
  by_contra no
  obtain ⟨a,y⟩ := (visible_iff hk he nz g).mp no
  have bound := unavoidable (swings hk he y (nz 0) g) c (δ:=0)
    (Eventually.of_forall fun s => by simp)
  linarith [abs_nonneg b,positive hk he a nz]

end
end SizeRead
