import ScalarIdealSpatial

/-! # Closure from the two possible scalar degrees of a kinetic block

The cutoff rule is a statement about operator commutators, hence it
acts on the entire polynomial wave. The pair with degree shift −2
has to vanish if either input is independent of scalar data. -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


variable {A B K : Op} {δ d e : ℤ} {a b : L} {p : Wave}

theorem ShiftsScalar.bracket (h : ShiftsScalar d A) (k : ShiftsScalar e B) :
    ShiftsScalar (d+e) (br A B) := by
  intro s u
  simp only [br_apply,map_sub,h s,k s,map_smul,smul_smul,char_add,smul_sub]
  rw [mul_comm (character 1 e s)]

/-- The only algebraic input needed from each of the two kinetic blocks. -/
structure PairRule (δ : ℤ) (K : Op) : Prop where
  degree : ShiftsScalar δ K
  unit : K seed = 0
  single : ∀ a, K (atom a) = 0
  pair : ∀ a b, ∃ c : L,
    br (br K (mult a)) (mult b) = (-2:ℂ) • mult c ∧
    (δ = 0 ∨ (δ = -2 ∧ (Geometry a ∨ Geometry b → mult c = 0)))

theorem PairRule.output (h : PairRule δ K) (ha : ShiftsScalar d (mult a))
    (hd : d = 0 ∨ 2 ≤ d) (hb : ShiftsScalar e (mult b)) (he : e = 0 ∨ 2 ≤ e) :
    br (br K (mult a)) (mult b) = 0 ∨
      ∃ c : L, br (br K (mult a)) (mult b) = (-2:ℂ) • mult c ∧
        ShiftsScalar (δ+d+e) (mult c) ∧
        ((δ+d+e = 0 ∨ 2 ≤ δ+d+e) ∧ (2 ≤ d → 2 ≤ δ+d+e)) := by
  obtain ⟨c,hc,r⟩ := h.pair a b
  have g := ((h.degree.bracket ha).bracket hb).scale ((-2:ℂ)⁻¹)
  rw [hc,inv_smul_smul₀ (show (-2:ℂ) ≠ 0 by norm_num)] at g
  rcases r with r|⟨r,hr⟩
  · exact Or.inr ⟨c,hc,g,by omega⟩
  · by_cases hh : d = 0 ∨ e = 0
    · have null := hr (hh.imp (fun h : d = 0 => (h ▸ ha : ShiftsScalar 0 (mult a)).geometry)
        (fun h : e = 0 => (h ▸ hb : ShiftsScalar 0 (mult b)).geometry))
      exact Or.inl (by rw [hc,null,smul_zero])
    · exact Or.inr ⟨c,hc,g,by omega⟩

theorem PairRule.two (h : PairRule δ K)
    (ha : ShiftsScalar d (mult a)) (hd : d = 0 ∨ 2 ≤ d)
    (hb : ShiftsScalar e (mult b)) (he : e = 0 ∨ 2 ≤ e) (hp : p ∈ safe) :
    br (br K (mult a)) (mult b) p ∈ safe ∧
      (2 ≤ d → br (br K (mult a)) (mult b) p ∈ away) := by
  rcases h.output ha hd hb he with k|⟨c,k,hc,g,g'⟩
  · rw [k,LinearMap.zero_apply]
    exact ⟨safe.zero_mem,fun _ => away.zero_mem⟩
  · rw [k,LinearMap.smul_apply]
    exact ⟨safe.smul_mem _ (safe_mult hc g hp),
      fun hd => away.smul_mem _ (safe_to_away hc (g' hd) hp)⟩

theorem PairRule.one (h : PairRule δ K) (ha : ShiftsScalar d (mult a))
    (hd : d = 0 ∨ 2 ≤ d) (hp : p ∈ safe) :
    br K (mult a) p ∈ safe ∧ (2 ≤ d → br K (mult a) p ∈ away) := by
  refine safe_induction hp (P := fun u =>
    br K (mult a) u ∈ safe ∧ (2 ≤ d → br K (mult a) u ∈ away)) ?_ ?_ ?_ ?_ ?_
  · dsimp only
    rw [map_zero]
    exact ⟨safe.zero_mem,fun _ => away.zero_mem⟩
  · dsimp only
    rw [br_apply,mult_seed,h.unit,h.single,map_zero,sub_zero]
    exact ⟨safe.zero_mem,fun _ => away.zero_mem⟩
  · intro u v hu hv
    rw [map_add]
    exact ⟨safe.add_mem hu.1 hv.1,fun d => away.add_mem (hu.2 d) (hv.2 d)⟩
  · intro c u hu
    rw [map_smul]
    exact ⟨safe.smul_mem c hu.1,fun d => away.smul_mem c (hu.2 d)⟩
  · intro e b u hb he hu ih
    rw [commute_apply]
    have k := h.two ha hd hb he hu
    exact ⟨safe.add_mem k.1 (safe_mult hb he ih.1),
      fun d => away.add_mem (k.2 d) (away_mult hb he (ih.2 d))⟩

theorem PairRule.on_safe (h : PairRule δ K) (hp : p ∈ safe) : K p ∈ safe := by
  refine safe_induction hp (P := fun u => K u ∈ safe) ?_ ?_ ?_ ?_ ?_
  · change K 0 ∈ safe
    rw [map_zero]; exact safe.zero_mem
  · change K seed ∈ safe
    rw [h.unit]; exact safe.zero_mem
  · intro u v hu hv
    rw [map_add]; exact safe.add_mem hu hv
  · intro c u hu
    rw [map_smul]; exact safe.smul_mem c hu
  · intro d a u ha hd hu ih
    rw [commute_apply]
    exact safe.add_mem (h.one ha hd hu).1 (safe_mult ha hd ih)

theorem PairRule.on_away (h : PairRule δ K) (hp : p ∈ away) : K p ∈ away := by
  refine away_induction hp (P := fun u => K u ∈ away) ?_ ?_ ?_ ?_
  · change K 0 ∈ away
    rw [map_zero]; exact away.zero_mem
  · intro u v hu hv
    rw [map_add]; exact away.add_mem hu hv
  · intro c u hu
    rw [map_smul]; exact away.smul_mem c hu
  · intro d a u ha hd hu
    rw [commute_apply]
    exact away.add_mem ((h.one ha (Or.inr hd) hu).2 hd)
      (safe_to_away ha hd (h.on_safe hu))

#print axioms PairRule.output
#print axioms PairRule.one
#print axioms PairRule.on_safe
#print axioms PairRule.on_away
end ADM.Quantum.Response.Order
