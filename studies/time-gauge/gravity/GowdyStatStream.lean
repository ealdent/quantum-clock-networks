import GowdyStat

/-! # Countably many independent preparations

A single measurable readout, chosen with only the launch time known,
works almost surely at each positive observation time. Each finite
stage uses a preassigned finite prefix of the independent preparations.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000


abbrev Stream := ℕ → Paired

attribute [local instance] bothY_probability

def iid (s t : ℝ) : Measure Stream :=
  Measure.infinitePi (fun _ : ℕ => bothY s t)

instance iid_probability (s t : ℝ) : IsProbabilityMeasure (iid s t) := by
  unfold iid
  infer_instance

def first (N : ℕ) (ω : Stream) : Data N := fun i => ω i.val

theorem first_measurable (N : ℕ) : Measurable (first N) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

theorem iid_first (s t : ℝ) (N : ℕ) : (iid s t).map (first N) = draws s t N := by
  let e : (Finset.range N) ≃ Fin N :=
    ⟨fun i => ⟨i.val,Finset.mem_range.mp i.property⟩,
      fun i => ⟨i.val,Finset.mem_range.mpr i.isLt⟩,fun _ => rfl,fun _ => rfl⟩
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin N => Paired) e
  have he : first N = E ∘ (Finset.range N).restrict := by
    funext ω i
    obtain ⟨j,rfl⟩ := e.surjective i
    unfold E
    rw [Function.comp_apply,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    rfl
  rw [he,← Measure.map_map E.measurable (Finset.measurable_restrict _),
    iid,Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e (fun _ : Fin N => bothY s t)

/-- Resolution at stage n and reciprocal upper limit of its calibration window. -/
def resolution (n : ℕ) := 1/((n:ℝ)+1)

def window (n : ℕ) := Icc (resolution n) ((n:ℝ)+1)

theorem resolution_pos (n : ℕ) : 0 < resolution n := by unfold resolution; positivity

theorem eventually_window {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop, t ∈ window n := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ht),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn h
  exact ⟨le_of_lt hn,h.trans (by linarith)⟩

structure Protocol where
  test : ℕ → Test
  copies : ℕ → ℕ
  table : ∀ n, (test n).Counts (copies n) → ℚ

def Protocol.Calibrated (P : Protocol) (s : ℝ) : Prop :=
  StrictMono P.copies ∧ ∀ n, 0 < P.copies n ∧ ∀ t ∈ window n,
    (draws s t (P.copies n)).real ((P.test n).failure (P.table n) t (resolution n)) ≤
      (1/2:ℝ)^n

theorem protocol {s : ℝ} (hs : 0 < s) (hinj : Separates s) :
    ∃ P : Protocol, P.Calibrated s := by
  have hh (n : ℕ) : ∃ (T : Test) (m : ℕ), 0 < m ∧ ∀ N : ℕ, m ≤ N →
      ∃ D : T.Counts N → ℚ, ∀ t ∈ window n,
        (draws s t N).real (T.failure D t (resolution n)) ≤ (1/2:ℝ)^n := by
    have hk : window n ⊆ Ioi 0 := fun _ hx => (resolution_pos n).trans_le hx.1
    obtain ⟨T,hT⟩ := uniform_reading hs hinj isCompact_Icc hk (resolution_pos n)
    exact ⟨T,hT _ (by positivity)⟩
  choose T m hm h using hh
  let N := fun n => ∑ i ∈ Finset.range (n+1), m i
  have hN (n : ℕ) : m n ≤ N n := by
    unfold N
    rw [Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  have hmono : StrictMono N := strictMono_nat_of_lt_succ fun n => by
    dsimp only [N]
    rw [Finset.sum_range_succ _ (n+1)]
    exact Nat.lt_add_of_pos_right (hm _)
  choose D hD using (fun n => h n (N n) (hN n))
  exact ⟨⟨T,N,D⟩,hmono,fun n => ⟨(hm n).trans_le (hN n),hD n⟩⟩

def Protocol.stage (P : Protocol) (n : ℕ) (ω : Stream) : ℝ :=
  (P.test n).answer (P.table n) (first (P.copies n) ω)

theorem Protocol.stage_measurable (P : Protocol) (n : ℕ) : Measurable (P.stage n) :=
  ((P.test n).answer_measurable (P.table n)).comp (first_measurable _)

theorem Protocol.stage_invariant (P : Protocol) (n : ℕ) (θ : ℕ → Tower) (ω : Stream) :
    P.stage n (fun i => turn (θ i) (ω i)) = P.stage n ω :=
  (P.test n).answer_invariant _ (fun i => θ i.val) (first _ ω)

#print axioms iid_first
#print axioms eventually_window
#print axioms protocol
#print axioms Protocol.stage_measurable
#print axioms Protocol.stage_invariant
end ADM.Gowdy.UV.Stat
