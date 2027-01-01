import TorusRicciTrace
import TorusRicciTidal

/-! # Recovering exact elapsed proper time from two canonical slices -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}


/-- The signed trace of the mixed expansion tensor, expressed using the
physical ADM momentum density, metric and reciprocal volume alone. -/
def expansion (z : Q) (π : Tensor R) (x : Point) : ℝ :=
  -(eval x (g z).w * eval x (pair π (g z).q) / 2)

/-- The branch orientation is that of increasing log scale. Lean's real
logarithm takes the logarithm of the absolute value off its positive ray. -/
def stamp (c S : ℝ) : ℝ :=
  2/(3*|c|) * (Real.log (S-3*c/4) - Real.log (S+3*c/4))

/-- A single-slice gravitational reading. It needs neither the normalized
lapse nor a trajectory to be evaluated. -/
def clockValue (u : Atlas s c) (d : State) (x : Point) : ℝ :=
  stamp c (expansion (u.z d) (u.W d).P x)

theorem expansion_eq (b : Gauge u) (γ : ℝ → State) (x : Point) (t : ℝ) :
    expansion (u.z (γ t)) (u.W (γ t)).P x = (data b γ x).expansion t := by
  rw [expansion,Slice.expansion_eq,at_pair _ (g (u.z (γ t))).sq]
  rfl

theorem stamp_rate {S : ℝ → ℝ} {t N : ℝ}
    (hd : HasDerivAt S (N*(3*(3*c^2/16) - (S t)^2)) t)
    (hgap : 3*(3*c^2/16) < (S t)^2) (hN : c*N < 0) :
    HasDerivAt (fun r => stamp c (S r)) |N| t := by
  have h₁ : S t - 3*c/4 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e] at hgap
    linarith
  have h₂ : S t + 3*c/4 ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e] at hgap
    linarith
  have hA := abs_pos.mpr (left_ne_zero_of_mul hN.ne)
  have habs : |N| = -(c*N)/|c| := by
    apply (eq_div_iff hA.ne').mpr
    rw [mul_comm,← abs_mul,abs_of_neg hN]
  have h' := (((hd.sub_const _).log h₁).sub ((hd.add_const _).log h₂)).const_mul (2/(3*|c|))
  convert h' using 1
  have e₁ : N * (3*(3*c^2/16) - (S t)^2) / (S t - 3*c/4) = -N * (S t + 3*c/4) := by
    apply (div_eq_iff h₁).mpr
    ring
  have e₂ : N * (3*(3*c^2/16) - (S t)^2) / (S t + 3*c/4) = -N * (S t - 3*c/4) := by
    apply (div_eq_iff h₂).mpr
    ring
  rw [habs,e₁,e₂]
  field_simp [hA.ne']
  ring

variable {γ : ℝ → State} {t ε p : ℝ} {j : Fin 5}

theorem clock_gap (h : Clock u j p ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    3*(3*c^2/16) < (expansion (u.z (γ t)) (u.W (γ t)).P x)^2 := by
  rw [expansion_eq b γ x]
  have hc := (on_path h.toTrajectory b ht x).self_of_nhds
  exact hc.expansion_gap (positive_definite (u.z (γ t)) x) (non_scalar h b ht x)

theorem time_rate (h : Clock u j p ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    HasDerivAt (fun r => clockValue u (γ r) x) |eval 0 (b.N (γ t))| t := by
  have hc := (on_path h.toTrajectory b ht x).self_of_nhds
  have hg := clock_gap h b ht x
  rw [expansion_eq b γ x] at hg
  have hh := stamp_rate hc.expansion_rate hg (b.oriented (γ t) x)
  have he : eval 0 (b.N (γ t)) = (data b γ x).N t := by
    change eval 0 (b.N (γ t)) = eval x (b.N (γ t))
    rw [((h.pure _ ht).gauge (h.inside _ ht) b).1,map_smul,map_smul,map_one,map_one]
  simp only [clockValue,expansion_eq b γ x,he]
  exact hh

/-- Exact recovery of metric proper time relative to the initial slice. -/
theorem elapsed (h : Clock u j p ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    clockValue u (γ t) x - clockValue u (γ 0) x = proper b γ t := by
  have hd := fun y (hy : y ∈ Ioo (-ε) ε) =>
    (time_rate h b hy x).sub_const (clockValue u (γ 0) x)
  exact isOpen_Ioo.eqOn_of_deriv_eq (f := fun y => clockValue u (γ y) x - clockValue u (γ 0) x)
    (g := proper b γ) isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (h.proper_deriv b hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv.trans (h.proper_deriv b hy).deriv.symm)
    h.start (by simp [proper]) ht

theorem elapsed_between (h : Clock u j p ε γ) (b : Gauge u)
    {r : ℝ} (hr : r ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    clockValue u (γ t) x - clockValue u (γ r) x = proper b γ t - proper b γ r := by
  rw [← elapsed h b ht x,← elapsed h b hr x]
  ring

theorem time_strict (h : Clock u j p ε γ) (x : Point) :
    StrictMonoOn (fun t => clockValue u (γ t) x) (Ioo (-ε) ε) := by
  obtain ⟨b⟩ := gauge_exists u
  intro r hr t ht hlt
  apply sub_pos.mp
  rw [elapsed_between h b hr ht x]
  exact sub_pos.mpr (h.proper_strict b hr ht hlt)

#print axioms clock_gap
#print axioms time_rate
#print axioms elapsed_between
#print axioms time_strict
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
