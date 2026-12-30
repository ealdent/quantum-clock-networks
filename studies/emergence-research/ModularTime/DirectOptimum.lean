import ModularTime.SeparablePrice

/-! Optimal logical states with uniform marginals. At a fixed v, the
lower bound on the outer diagonal for a phase-averaged product plus a
diagonal remainder is r ≥ v/2. At this symmetry it is exactly ppt. -/
namespace ModularTime.Coordination
open Real
noncomputable section

theorem en_mul (x y : ℝ) : en (x*y) = x*en y + y*en x := by
  by_cases h : x = 0
  · simp [h,en]
  by_cases k : y = 0
  · simp [k,en]
  unfold en
  rw [log_mul h k]
  ring

private theorem uniform (x : ℝ) : rel x (1/4) = en (4*x)/4 := by
  rw [en_mul]
  unfold rel en
  rw [log_div one_ne_zero (by norm_num : (4 : ℝ) ≠ 0), log_one]
  ring

variable {r a v : ℝ}

def evenState (hv : 0 ≤ v) (hr : 0 ≤ r) (limit : v ≤ 1-2*r) : State v :=
  ⟨r,1/2-r,1/2-r,r,v,hr,hr,by ring,hv,by ring,by linarith⟩

theorem explicit_mixture (hv : 0 ≤ v) (hr : 0 ≤ r) (limit : v ≤ 1-2*r)
    (ppt : (evenState hv hr limit).ppt) :
    v/2 ≤ r ∧ v/2 ≤ 1/2-r := by
  have h := (evenState hv hr limit).outside ppt
  change v ≤ r + r at h
  constructor <;> linarith

theorem even_price (hv : 0 ≤ v) (hr : 0 ≤ r) (limit : v ≤ 1-2*r) :
    (evenState hv hr limit).info =
    (2*en (4*r)+en (2-4*r+2*v)+en (2-4*r-2*v))/4 := by
  let ρ := evenState hv hr limit
  have z : ρ.R = 1/4 := by change (r+(1/2-r))*(r+(1/2-r)) = 1/4; ring
  have u : ρ.A = 1/4 := by change (r+(1/2-r))*(1/2-r+r) = 1/4; ring
  have q : ρ.B = 1/4 := by change (1/2-r+r)*(r+(1/2-r)) = 1/4; ring
  have s : ρ.S = 1/4 := by change (1/2-r+r)*(1/2-r+r) = 1/4; ring
  change ρ.info = _
  unfold State.info
  rw [z,u,q,s]
  let a := (2-4*r+2*v)/4
  let b := (2-4*r-2*v)/4
  have h : block (1/2-r) (1/2-r) v (1/4) (1/4) = rel a (1/4)+rel b (1/4) := by
    unfold block rel
    rw [show (1/2-r+(1/2-r)+v)/2 = a by unfold a; ring,
        show (1/2-r+(1/2-r)-v)/2 = b by unfold b; ring]
    unfold a b
    ring
  change rel r (1/4) + block (1/2-r) (1/2-r) v (1/4) (1/4) + rel r (1/4) = _
  rw [h,uniform,uniform,uniform,show 4*a = 2-4*r+2*v by unfold a; ring,
    show 4*b = 2-4*r-2*v by unfold b; ring]
  ring

theorem realize (hv : 0 ≤ v) (h : v ≤ 1) :
    ∃ ρ : State v, ρ.info = 2*binary v ∧ (1-2*v ≥ v^2 → ρ.ppt) := by
  let r := (1-v^2)/4
  have hr : 0 ≤ r := by unfold r; nlinarith
  have limit : v ≤ 1-2*r := by unfold r; nlinarith [sq_nonneg (1-v)]
  refine ⟨evenState hv hr limit, ?_, ?_⟩
  · rw [even_price, show 4*r = (1+v)*(1-v) by unfold r; ring,
      show 2-(1+v)*(1-v)+2*v = (1+v)*(1+v) by ring,
      show 2-(1+v)*(1-v)-2*v = (1-v)*(1-v) by ring,
      en_mul, en_mul, en_mul, binary]
    ring
  · intro a
    change v^2 ≤ 4*r*r
    have p : v ≤ 2*r := by unfold r; linarith
    nlinarith

theorem realize_strong (hv : 0 ≤ v) (h : v ≤ 1/2) :
    ∃ ρ : State v, ρ.info = strong v ∧ ρ.ppt := by
  have limit : v ≤ 1-2*(v/2) := by linarith
  refine ⟨evenState hv (show 0 ≤ v/2 by positivity) limit, ?_, ?_⟩
  · rw [even_price, show 4*(v/2) = 2*v by ring, sub_add_cancel,
      show 2-2*v-2*v = 2*(1-2*v) by ring, en_mul, en_mul 2, strong]
    rw [show en 2 = 2*log 2 from rfl]
    ring
  · change v^2 ≤ 4*(v/2)*(v/2)
    exact le_of_eq (by ring)

theorem optimum (hv : 0 < v) (h : v < 1) :
    IsLeast {i | ∃ ρ : State v, ρ.info = i} (2*binary v) := by
  obtain ⟨σ,e,-⟩ := realize hv.le h.le
  exact ⟨⟨σ,e⟩,by rintro i ⟨ρ,rfl⟩; exact ρ.price hv h⟩

theorem ppt_optimum (hv : 0 < v) (h : v ≤ 1/2) :
    IsLeast {i | ∃ ρ : State v, ρ.info = i ∧ ρ.ppt}
      (if v^2 ≤ 1-2*v then 2*binary v else strong v) := by
  split
  next hlow =>
    obtain ⟨σ,e,k⟩ := realize hv.le (by linarith)
    exact ⟨⟨σ,e,k hlow⟩,by rintro i ⟨ρ,rfl,-⟩; exact ρ.price hv (by linarith)⟩
  next hhigh =>
    refine ⟨realize_strong hv.le h,?_⟩
    rintro i ⟨ρ,rfl,ppt⟩
    rcases h.eq_or_lt with hh|hh
    · subst v
      exact (ρ.full_price ppt).ge
    exact ρ.strong_price ppt hv (by linarith) hh

end
end ModularTime.Coordination
