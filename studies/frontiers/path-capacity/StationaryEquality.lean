import Frontiers.path_capacity.extensions.Resonance

/-! Full equality classification for arbitrary Hamiltonian degeneracies and Borel priors. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} (C : Clock d)

theorem antipodal {x : ℝ} (h : x = π ∨ x = -π) : wave x = -1 := by
  have b : wave (-π) = -1 := by simp [wave,Complex.exp_pi_mul_I]
  rcases h with rfl|rfl
  · rw [wave_neg] at b
    simpa using congrArg star b
  exact b

variable {L : ℝ}

theorem prepares (r : C.resonant L) : C.quiet (C.source.average balanced) := by
  obtain ⟨a,b,h,g,_⟩ := r
  have z (i : Fin d) (p : 0 < C.p i) : C.energy i = a.val ∨ C.energy i = b.val := by
    let e : C.active := ⟨C.energy i,C.occupied p⟩
    have k : e ∈ ({a,b} : Finset C.active) := h ▸ mem_univ e
    rw [mem_insert,mem_singleton] at k
    exact k.imp (congrArg Subtype.val) (congrArg Subtype.val)
  intro i j ne
  rw [C.average_cell]
  rcases (C.pos i).eq_or_lt with u|u
  · simp [← u]
  rcases (C.pos j).eq_or_lt with v|v
  · simp [← v]
  have m : wave (C.energy i - C.energy j) = -1 := by
    apply antipodal
    rcases z i u with p|p <;> rcases z j v with q|q
    · exact (ne (p.trans q.symm)).elim
    · exact .inl (by linarith)
    · exact .inr (by linarith)
    exact (ne (p.trans q.symm)).elim
  rw [endpoint_average]
  simp [start,finish,m,show wave 0 = 1 by simp [wave]]

theorem resonant_length (r : C.resonant L) (lo : 0 ≤ L) : C.spread = L := by
  obtain ⟨a,b,h,g,q⟩ := r
  have e := (C.two_sums h (fun e => by subst b;linarith [pi_pos])).2.1
  rw [g,q,div_pow,div_mul_cancel₀ _ (by positivity : π^2 ≠ 0)] at e
  have k : 0 ≤ C.spread := Real.sqrt_nonneg _
  nlinarith

theorem resonant_entropy [NeZero d] (r : C.resonant L) :
    C.source.information balanced = ceiling L := by
  rw [C.classical_value balanced (C.prepares r)]
  obtain ⟨a,b,h,g,q⟩ := r
  rw [(C.two_sums h (fun e => by subst b;linarith [pi_pos])).2.2,q]
  rfl

theorem equality [NeZero d] (μ : Measure Interval) [IsProbabilityMeasure μ]
    (lo : 0 < L) (hi : L ≤ π/2) :
    C.quiet (C.source.average μ) ∧ C.source.budget L ∧ C.source.information μ = ceiling L ↔
      C.resonant L ∧ μ = balanced := by
  constructor
  · rintro ⟨h,b,e⟩
    obtain ⟨len,card⟩ := (C.bound μ h b hi).2 lo e
    have r := C.pair_criterion card ((C.classical_value μ h).symm.trans e) len lo.le hi
    exact ⟨r,C.resonant_law μ h r⟩
  rintro ⟨r,rfl⟩
  exact ⟨C.prepares r,(C.length_iff _).mpr (C.resonant_length r lo.le).le,
    C.resonant_entropy r⟩

end
end PathClock.Clock
