import ClockFlow.Bonds

/-! Two scalar link probes. Keeping a resonance determines the calibrated
phase and impedance. Keeping all site weights forces a two-valued response. -/
noncomputable section
namespace ClockFlow.Bonds
open Complex
open scoped ComplexConjugate
variable {V : Type*} [DecidableEq V] {L : Law V} {e : Bond V} {x d : V → ℂ} {z : ℂ}

def Probe (L : Law V) (e : Bond V) (z : ℂ) := ∃ x, twist L e z x = 0 ∧ x ≠ 0
def Uniform (L : Law V) (e : Bond V) (z : ℂ) := ∃ x, twist L e z x = 0 ∧ Flat x

def Tests (L : Law V) (e : Bond V) := Uniform L e I ∧ Uniform L e (-I)

def fieldOf (d : V → ℂ) (z : ℂ) : V → ℂ := 1 + (z-1) • d

omit [DecidableEq V] in
theorem field_apply (d : V → ℂ) (z : ℂ) (i : V) :
    fieldOf d z i = 1 + (z-1)*d i := rfl

structure Drop (L : Law V) (e : Bond V) (d : V → ℂ) : Prop where
  real : conj e.g = e.g
  start : d e.a = 0
  finish : d e.b = 1
  eqn : L d = e.g • dip e

structure Cut (L : Law V) (e : Bond V) (d : V → ℂ) : Prop extends Drop L e d where
  binary : ∀ k, d k = 0 ∨ d k = 1

theorem Uniform.probe (p : Uniform L e z) : Probe L e z := by
  obtain ⟨x,h,f⟩ := p
  exact ⟨x,h,fun w => (f e.a).nz (congrFun w e.a)⟩

theorem notOne : I ≠ 1 := by
  intro w
  have f := congrArg im w
  norm_num at f

theorem negNotOne : -I ≠ 1 := by
  intro w
  have f := congrArg im w
  norm_num at f

variable [Fintype V]

theorem anchor_nonzero (h : Simple L) (uz : UnitPhase z) (ne : z ≠ 1)
    (p : twist L e z x = 0) (live : x ≠ 0) : x e.a ≠ 0 := by
  intro k
  have q := (at_endpoints h uz ne p).2
  rw [k,mul_zero,zero_smul] at q
  exact live (funext fun i => (h.only _ q i e.a).trans k)

theorem normalized (h : Simple L) (uz : UnitPhase z) (ne : z ≠ 1)
    (p : Probe L e z) : ∃ x, twist L e z x = 0 ∧ x e.a = 1 := by
  obtain ⟨x,t,w⟩ := p
  exact ⟨(x e.a)⁻¹ • x,by rw [map_smul,t,smul_zero],inv_mul_cancel₀ (anchor_nonzero h uz ne t w)⟩

omit [Fintype V] in
theorem normalized_flat (p : Uniform L e z) : ∃ x, twist L e z x = 0 ∧ x e.a = 1 ∧ Flat x := by
  obtain ⟨x,t,w⟩ := p
  exact ⟨conj (x e.a) • x,by rw [map_smul,t,smul_zero],w e.a,fun k => (w e.a).bar.prod (w k)⟩

theorem extract (h : Simple L) (uz : UnitPhase z) (ne : z ≠ 1)
    (p : Probe L e z) :
    ∃ d, d e.a = 0 ∧ L d = conj e.g • dip e ∧ e.g*(1+(z-1)*d e.b) = z*conj e.g := by
  obtain ⟨x,t,a⟩ := normalized h uz ne p
  obtain ⟨v,w⟩ := at_endpoints h uz ne t
  rw [a,mul_one] at v w
  let d := (z-1)⁻¹ • (x-1)
  have eq : (z-1) • d = x-1 := smul_inv_smul₀ (sub_ne_zero.mpr ne) _
  refine ⟨d, by simp [d,a],?_,?_⟩
  · unfold d
    rw [map_smul,map_sub,h.zero,sub_zero,w,mul_smul,inv_smul_smul₀ (sub_ne_zero.mpr ne)]
  have k : (z-1)*d e.b = x e.b - 1 := congrFun eq e.b
  rw [k,add_sub_cancel,v]

theorem drop_of_probes (h : Simple L) (p : Probe L e I) (q : Probe L e (-I)) :
    ∃ d, Drop L e d := by
  obtain ⟨d,a,t,w⟩ := extract h unitI notOne p
  obtain ⟨d',b,v,k⟩ := extract h unitNegI negNotOne q
  have g := h.pinned (t.trans v.symm) (a.trans b.symm)
  subst d'
  have z : e.g*d e.b = e.g := by linear_combination -(w+k)/2
  have f := mul_left_cancel₀ e.live (z.trans (mul_one _).symm)
  have real : conj e.g = e.g := by
    apply mul_left_cancel₀ I_ne_zero
    rw [f] at w
    linear_combination -w
  exact ⟨d,real,a,f,by rw [t,real]⟩

theorem Drop.unique (g : Drop L e d) (h : Simple L) (uz : UnitPhase z) (ne : z ≠ 1)
    (t : twist L e z x = 0) :
    x = x e.a • fieldOf d z := by
  apply h.pinned (i := e.a)
  · rw [(at_endpoints h uz ne t).2,fieldOf,map_smul,map_add,h.zero,map_smul,g.eqn,g.real,
      zero_add,smul_smul,smul_smul]
    congr 1
    ring
  simp [field_apply,g.start]

theorem Drop.solution (g : Drop L e d) (h : Simple L) (uz : UnitPhase z) :
    twist L e z (fieldOf d z) = 0 := by
  rw [twist_zero,force,field_apply,field_apply,g.start,g.finish,mul_zero,add_zero,
    mul_one,mul_one,show 1+(z-1)=z by ring,g.real]
  have e' : (conj z-1)*e.g*z = -((z-1)*e.g) := by
    have h' : conj z*z=1 := uz
    linear_combination e.g*h'
  rw [e',fieldOf,map_add,h.zero,map_smul,g.eqn,zero_add,smul_smul,dip,smul_sub,neg_smul]
  abel

omit [Fintype V] [DecidableEq V] in
theorem binary_of_flat {t : ℂ} (p : UnitPhase (1+(I-1)*t))
    (q : UnitPhase (1+(-I-1)*t)) : t=0 ∨ t=1 := by
  have a := congrArg re (show conj (1+(I-1)*t)*(1+(I-1)*t) = 1 from p)
  have b := congrArg re (show conj (1+(-I-1)*t)*(1+(-I-1)*t) = 1 from q)
  simp [mul_re,mul_im] at a b
  have im0 : t.im = 0 := by linarith
  have r : t.re*(t.re-1)=0 := by rw [im0] at a; linarith
  rcases mul_eq_zero.mp r with v|v
  · left; exact Complex.ext v im0
  right; exact Complex.ext (sub_eq_zero.mp v) im0

theorem cut_of_tests (h : Simple L) (p : Tests L e) : ∃ d, Cut L e d := by
  obtain ⟨d,g⟩ := drop_of_probes h p.1.probe p.2.probe
  obtain ⟨x,t,a,w⟩ := normalized_flat p.1
  obtain ⟨y,v,b,f⟩ := normalized_flat p.2
  rw [g.unique h unitI notOne t,a,one_smul] at w
  rw [g.unique h unitNegI negNotOne v,b,one_smul] at f
  exact ⟨d,g,fun i => binary_of_flat (w i) (f i)⟩

end ClockFlow.Bonds
