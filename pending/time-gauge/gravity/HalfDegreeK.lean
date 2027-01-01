import HalfDegree

/-! # The half-density kinetic operator preserves the leading-factor filtration -/
noncomputable section
namespace ADM.Quantum.Half.Dual.Degree
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1040000

variable {v : Interaction} {p : Wave} {n : ℕ} {a : L} (N : R)

theorem commuted (h : Degree v n p) (ha : Allowed v a) :
    Degree v n (br (halfK N) (mult a) p) := by
  induction h with
  | base m =>
    rw [br_apply,mult_seed,halfK_atom,halfK_seed,map_zero,sub_zero]
    exact zero _ _
  | add _ _ x y => rw [map_add]; exact x.add y
  | scale c _ x => rw [map_smul]; exact scale _ x
  | @low k q b hb hq ih =>
    have e := LinearMap.congr_fun (halfK_double N a b) q
    rw [br_apply,LinearMap.smul_apply,sub_eq_iff_eq_add] at e
    rw [e]
    exact (scale _ (low (ha.cross (.inl hb) N) hq)).add (low hb ih)
  | @high k q f hq ih =>
    have e := LinearMap.congr_fun (halfK_double N a (generator v f)) q
    rw [br_apply,LinearMap.smul_apply,sub_eq_iff_eq_add] at e
    rw [e]
    exact (scale _ (low (ha.cross (generator_allowed v f) N) hq.succ)).add (high f ih)

theorem kinetic (h : Degree v n p) : Degree v n (halfK N p) := by
  induction h with
  | base m => rw [halfK_seed]; exact zero _ _
  | add _ _ x y => rw [map_add]; exact x.add y
  | scale c _ x => rw [map_smul]; exact scale _ x
  | @low k q b hb hq ih =>
    have c := commuted N hq (Or.inl hb)
    rw [br_apply] at c
    have t := c.add (low hb ih)
    rwa [sub_add_cancel] at t
  | @high k q f hq ih =>
    have c := commuted N hq (generator_allowed v f)
    rw [br_apply] at c
    have t := c.succ.add (high f ih)
    rwa [sub_add_cancel] at t

theorem split (u : Interaction) (Λ : ℝ) (q : Wave) :
    mult (generator (effective u Λ) N) q =
      halfH u Λ N q - (halfK N q + mult (subleading N) q) := by
  rw [halfH_base,split_halfU,mult_add,LinearMap.add_apply,LinearMap.add_apply]
  abel

#print axioms commuted
#print axioms kinetic
#print axioms split
end ADM.Quantum.Half.Dual.Degree
