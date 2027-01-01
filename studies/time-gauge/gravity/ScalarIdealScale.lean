import ScalarIdealBase

/-! # Restriction to the zero scalar slice is exactly the positive-factor quotient -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


variable {p q : Wave} {a : L} {d : ℤ}

theorem safe_projection (hp : p ∈ safe) :
    ∃ q ∈ safe, Eigen rho 1 0 q ∧ p - q ∈ away := by
  have zero : Eigen rho 1 0 0 := (stabilizer rho 1 0).zero_mem
  refine safe_induction hp (P := fun u => ∃ q ∈ safe, Eigen rho 1 0 q ∧ u - q ∈ away)
    ?_ ?_ ?_ ?_ ?_
  · exact ⟨0,safe.zero_mem,zero,by rw [sub_self]; exact away.zero_mem⟩
  · exact ⟨seed,safe_seed,fun t => by rw [rho_seed,char_const,one_smul],
      by rw [sub_self]; exact away.zero_mem⟩
  · rintro u v ⟨q,hq,eq,dq⟩ ⟨r,hr,er,dr⟩
    refine ⟨q+r,safe.add_mem hq hr,eq.add er,?_⟩
    rw [add_sub_add_comm]
    exact away.add_mem dq dr
  · rintro c u ⟨q,hq,eq,dq⟩
    refine ⟨c • q,safe.smul_mem c hq,eq.scale c,?_⟩
    simpa only [smul_sub] using away.smul_mem c dq
  · rintro d a u ha (rfl|hd) hu ⟨q,hq,eq,dq⟩
    · refine ⟨mult a q,safe_mult ha (Or.inl rfl) hq,?_,?_⟩
      · simpa only [add_zero] using ha.on_eigen eq
      · rw [←map_sub]
        exact away_mult ha (Or.inl rfl) dq
    · exact ⟨0,safe.zero_mem,zero,by rw [sub_zero]; exact safe_to_away ha hd hu⟩

theorem away_iff (hp : p ∈ safe) : p ∈ away ↔ ∀ z, p.val (fixed z 0) = 0 := by
  refine ⟨away_zero,?_⟩
  intro h
  obtain ⟨q,_,e,r⟩ := safe_projection hp
  have he : q = 0 := by
    apply Subtype.ext
    funext z
    have f := away_zero r z
    rw [Submodule.coe_sub,Pi.sub_apply,h,zero_sub,neg_eq_zero] at f
    rw [degree_zero_at e z,f]
    rfl
  rwa [he,sub_zero] at r

theorem safe_rho (s : ℝ) (hp : p ∈ safe) : rho s p ∈ safe := by
  refine safe_induction hp (P := fun u => rho s u ∈ safe) ?_ ?_ ?_ ?_ ?_
  · change rho s 0 ∈ safe
    rw [map_zero]; exact safe.zero_mem
  · change rho s seed ∈ safe
    rw [rho_seed]; exact safe_seed
  · intro u v hu hv
    rw [map_add]; exact safe.add_mem hu hv
  · intro c u hu
    rw [map_smul]; exact safe.smul_mem c hu
  · intro d a u ha hd _ hu
    rw [ha]
    exact safe.smul_mem _ (safe_mult ha hd hu)

theorem away_rho (s : ℝ) (hp : p ∈ away) : rho s p ∈ away := by
  apply (away_iff (safe_rho s (away_le_safe hp))).mpr
  intro z
  rw [rho_at,show phi (fixed z 0) = 0 from rfl,smul_zero,away_zero hp]

theorem safe_spin_sub (s : ℝ) (hp : p ∈ safe) : rho s p - p ∈ away := by
  apply (away_iff (safe.sub_mem (safe_rho s hp) hp)).mpr
  intro z
  rw [Submodule.coe_sub,Pi.sub_apply,rho_at,show phi (fixed z 0) = 0 from rfl,smul_zero]
  exact sub_self _

theorem ShiftsScalar.pull_label (ha : ShiftsScalar d (mult a)) (t : ℝ) :
    ShiftsScalar d (mult (pull t a)) := by
  have e : atom (pull t a) = pre t (atom a) := by
    apply Subtype.ext
    funext z
    rw [pre_at,atom_apply,atom_apply,pull_value]
  apply ShiftsScalar.of_atom
  rw [e]
  exact ha.atom_eigen.comm (fun s => rho_pre s t)

theorem safe_pre_mult (t : ℝ) (a : L) (p : Wave) :
    pre t (mult a p) = mult (pull t a) (pre t p) := by
  apply Subtype.ext
  funext z
  rw [pre_at,mult_apply,mult_apply,pull_value,pre_at]

theorem safe_pre (t : ℝ) (hp : p ∈ safe) : pre t p ∈ safe := by
  refine safe_induction hp (P := fun u => pre t u ∈ safe) ?_ ?_ ?_ ?_ ?_
  · change pre t 0 ∈ safe
    rw [map_zero]; exact safe.zero_mem
  · have e : pre t seed = seed := by
      apply Subtype.ext
      funext z
      rw [pre_at,seed_apply,seed_apply]
    change pre t seed ∈ safe
    rw [e]; exact safe_seed
  · intro u v hu hv
    rw [map_add]; exact safe.add_mem hu hv
  · intro c u hu
    rw [map_smul]; exact safe.smul_mem c hu
  · intro d a u ha hd _ hu
    rw [safe_pre_mult]
    exact safe_mult (ha.pull_label _) hd hu

theorem away_pre (t : ℝ) (hp : p ∈ away) : pre t p ∈ away := by
  refine away_induction hp (P := fun u => pre t u ∈ away) ?_ ?_ ?_ ?_
  · change pre t 0 ∈ away
    rw [map_zero]; exact away.zero_mem
  · intro u v hu hv
    rw [map_add]; exact away.add_mem hu hv
  · intro c u hu
    rw [map_smul]; exact away.smul_mem c hu
  · intro d a u ha hd hu
    rw [safe_pre_mult]
    exact safe_to_away (ha.pull_label _) hd (safe_pre t hu)

#print axioms safe_projection
#print axioms away_iff
#print axioms safe_spin_sub
#print axioms safe_rho
#print axioms away_rho
#print axioms safe_pre
#print axioms away_pre
end ADM.Quantum.Response.Order
