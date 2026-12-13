module

public import CriticalCollapse.Proofs.Ode.RadiusOde

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- P52G-DATAR,: an explicit smooth radius datum for
the source ODE with linear logarithmic lapse `ℓ(V)=M V` and constant scalar.
It has radius `ε/2` and outgoing derivative `p₀` at zero. No coefficient
bound on M occurs in the node's stated H5/H7 hypotheses. -/
noncomputable def counterRadius (ε p₀ M V : ℝ) : ℝ :=
  ε/2 + p₀/M * (Real.exp (M*V)-1)

/-- P52G-DATAR,: the outgoing derivative of the
explicit radius datum. Its growth factor `exp(M V)` is uncontrolled by H5/H7. -/
noncomputable def counterOutgoing (p₀ M V : ℝ) : ℝ := p₀ * Real.exp (M*V)

/-- Graph node P52G-DATAR (source L.1955–1956), counterexample helper:
the linear logarithmic lapse is an allowed degree-k Taylor datum for k ≥ 1. -/
theorem p52gDatar_linearTaylor {k : ℕ} (hk : 1 ≤ k) (M V : ℝ) :
    Ode.taylorPoly k (fun j => if j=1 then M else 0) V = M*V := by
  classical
  unfold Ode.taylorPoly
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

/-- Graph node P52G-DATAR (source L.1960–1963), counterexample helper:
the explicit radius has the required first derivative. -/
theorem p52gDatar_counterRadius_derivative {ε p₀ M V : ℝ} (hM : M ≠ 0) :
    HasDerivAt (counterRadius ε p₀ M) (counterOutgoing p₀ M V) V := by
  have h := (hasDerivAt_const V (ε/2)).add
    ((((hasDerivAt_id V).const_mul M).exp.sub_const 1).const_mul (p₀/M))
  convert h using 1
  · rfl
  · dsimp [counterOutgoing]
    field_simp
    ring

/-- Graph node P52G-DATAR (source L.1960–1963), counterexample helper:
the outgoing derivative solves `p′=M p`; the scalar coefficient is zero. -/
theorem p52gDatar_counterOutgoing_derivative (p₀ M V : ℝ) :
    HasDerivAt (counterOutgoing p₀ M) (M*counterOutgoing p₀ M V) V := by
  have h := (((hasDerivAt_id V).const_mul M).exp).const_mul p₀
  convert h using 1
  · rfl
  · dsimp [counterOutgoing]
    ring

/-- Graph node P52G-DATAR (source L.1960–1963), counterexample helper:
both initial data agree exactly, so the H5 and H7 errors can be zero. -/
theorem p52gDatar_counter_initial (ε p₀ M : ℝ) :
    counterRadius ε p₀ M 0 = ε/2 ∧ counterOutgoing p₀ M 0 = p₀ := by
  simp [counterRadius,counterOutgoing]

/-- Graph node P52G-DATAR (source L.1960–1963): on any nondegenerate
closed data interval, this explicit smooth datum solves the exact within-domain
radius ODE `q″ = ℓ′ q′ - q(φ′)²`, with `ℓ(V)=M V`, `φ(V)=0`. -/
theorem p52gDatar_counter_ode {ε p₀ M V₀ : ℝ} (hM : M ≠ 0) (hV₀ : 0 < V₀) :
    ContDiffOn ℝ 3 (counterRadius ε p₀ M) (Icc 0 V₀) ∧
    ∀ V ∈ Icc 0 V₀,
      derivWithin (counterRadius ε p₀ M) (Icc 0 V₀) V = counterOutgoing p₀ M V ∧
      derivWithin (derivWithin (counterRadius ε p₀ M) (Icc 0 V₀)) (Icc 0 V₀) V =
        M * derivWithin (counterRadius ε p₀ M) (Icc 0 V₀) V -
          counterRadius ε p₀ M V * (0:ℝ)^2 := by
  have hreg : ContDiff ℝ 3 (counterRadius ε p₀ M) := by
    unfold counterRadius
    fun_prop
  have hd : EqOn (derivWithin (counterRadius ε p₀ M) (Icc 0 V₀))
      (counterOutgoing p₀ M) (Icc 0 V₀) := by
    intro V hV
    exact (p52gDatar_counterRadius_derivative hM).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hV₀ V hV)
  refine ⟨hreg.contDiffOn,fun V hV => ⟨hd hV,?_⟩⟩
  rw [derivWithin_congr hd (hd hV), hd hV,
    (p52gDatar_counterOutgoing_derivative p₀ M V).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hV₀ V hV)]
  ring

/-- Graph node P52G-DATAR (source L.1955–1963), counterexample certificate:
the explicit radius satisfies precisely the landed radius-ODE interface,
using the existing degree-k Taylor polynomial and its actual derivatives. -/
theorem p52gDatar_counter_taylor_ode {k : ℕ} (hk : 1 ≤ k)
    {ε p₀ M V₀ : ℝ} (hM : M ≠ 0) (hV₀ : 0 < V₀) :
    ∀ V ∈ Icc 0 V₀,
      derivWithin (derivWithin (counterRadius ε p₀ M) (Icc 0 V₀)) (Icc 0 V₀) V =
        deriv (Ode.taylorPoly k (fun j => if j=1 then M else 0)) V *
          derivWithin (counterRadius ε p₀ M) (Icc 0 V₀) V -
        (deriv (Ode.taylorPoly k (fun _ => 0)) V)^2 * counterRadius ε p₀ M V := by
  have hl : Ode.taylorPoly k (fun j => if j=1 then M else 0) = (fun V => M*V) :=
    funext (p52gDatar_linearTaylor hk M)
  have hφ : Ode.taylorPoly k (fun _ => 0) = (fun _ => 0) := by
    funext V
    simp [Ode.taylorPoly]
  intro V hV
  rw [hl,hφ,deriv_const_mul_id,deriv_const]
  simpa only [zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_mul,sub_zero] using
    ((p52gDatar_counter_ode hM hV₀).2 V hV).2

/-- Graph node P52G-DATAR (DEPGRAPH, SOURCE_HYPOTHESES), contract obstruction:
for any positive initial outgoing datum, any V>0 and any proposed bound B,
an allowed positive linear lapse coefficient gives `p(V)>B`. Thus H5/H7 and the radius
ODE alone cannot imply the uniform estimate in the node. The cited proof's
H3/H12 coefficient bounds are essential additional source hypotheses. -/
theorem p52gDatar_counter_unbounded {p₀ V : ℝ} (hp₀ : 0 < p₀) (hV : 0 < V) (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ B < counterOutgoing p₀ M V := by
  let N := max 1 (B/p₀+1)
  let M := N/V
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM : 0 < M := div_pos hN hV
  have hbig : B/p₀+1 ≤ N := le_max_right _ _
  have he : N+1 ≤ Real.exp N := Real.add_one_le_exp N
  have hquot : B/p₀ < Real.exp N := by linarith
  have hMV : M*V=N := div_mul_cancel₀ N hV.ne'
  refine ⟨M,hM,?_⟩
  simpa [counterOutgoing,hMV,mul_comm] using (div_lt_iff₀ hp₀).mp hquot

/-- Graph node P52G-DATAR (DEPGRAPH, CONSTANT_SCOPE), quantitative obstruction:
at any ε>0, with the H5/H7 initial values exact and any prescribed C,
there is a smooth datum solving the source ODE on any [0,V₀] whose outgoing
derivative exceeds C ε^(w+1). The node's stated hypotheses therefore do
not control its asserted constant C(n,|Λ|,k,C_H). -/
theorem p52gDatar_counter_refutes_uniform {ε κ V₀ : ℝ}
    (hε : 0 < ε) (hκ : 0 < κ) (hV₀ : 0 < V₀) (w C : ℝ) :
    ∃ M : ℝ, 0 < M ∧
      counterRadius ε ((κ/2)*ε^(w+1)) M 0 = ε/2 ∧
      derivWithin (counterRadius ε ((κ/2)*ε^(w+1)) M) (Icc 0 V₀) 0 =
        (κ/2)*ε^(w+1) ∧
      C*ε^(w+1) <
        |derivWithin (counterRadius ε ((κ/2)*ε^(w+1)) M) (Icc 0 V₀) V₀| := by
  let p₀ := (κ/2)*ε^(w+1)
  have hp₀ : 0 < p₀ := mul_pos (by linarith) (Real.rpow_pos_of_pos hε _)
  obtain ⟨M,hM,hbig⟩ := p52gDatar_counter_unbounded hp₀ hV₀ (C*ε^(w+1))
  have hode := (p52gDatar_counter_ode (ε := ε) (p₀ := p₀) hM.ne' hV₀).2
  refine ⟨M,hM,(p52gDatar_counter_initial ε p₀ M).1,?_,?_⟩
  · rw [(hode 0 ⟨le_rfl,hV₀.le⟩).1]
    exact (p52gDatar_counter_initial ε p₀ M).2
  · have hpos : 0 < counterOutgoing p₀ M V₀ := mul_pos hp₀ (Real.exp_pos _)
    rw [(hode V₀ ⟨hV₀.le,le_rfl⟩).1,abs_of_pos hpos]
    exact hbig

/-- Graph node P52G-DATAR (SOURCE_HYPOTHESES and CONSTANT_SCOPE),
contract obstruction with the full small-ε quantifier: for any proposed C
one fixed linear log-lapse coefficient violates the outgoing derivative
estimate for every ε>0, including arbitrarily small ε. Thus allowing a
data-dependent smallness threshold cannot repair the missing coefficient bound. -/
theorem p52gDatar_counter_no_uniform_family {κ V₀ : ℝ}
    (hκ : 0 < κ) (hV₀ : 0 < V₀) (w C : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε →
      counterRadius ε ((κ/2)*ε^(w+1)) M 0 = ε/2 ∧
      derivWithin (counterRadius ε ((κ/2)*ε^(w+1)) M) (Icc 0 V₀) 0 =
        (κ/2)*ε^(w+1) ∧
      C*ε^(w+1) <
        |derivWithin (counterRadius ε ((κ/2)*ε^(w+1)) M) (Icc 0 V₀) V₀| := by
  obtain ⟨M,hM,hbig⟩ := p52gDatar_counter_unbounded (by linarith : 0 < κ/2) hV₀ C
  refine ⟨M,hM,fun ε hε => ?_⟩
  let p₀ := (κ/2)*ε^(w+1)
  have hp₀ : 0 < p₀ := mul_pos (by linarith) (Real.rpow_pos_of_pos hε _)
  have hode := (p52gDatar_counter_ode (ε := ε) (p₀ := p₀) hM.ne' hV₀).2
  refine ⟨(p52gDatar_counter_initial ε p₀ M).1,?_,?_⟩
  · rw [(hode 0 ⟨le_rfl,hV₀.le⟩).1]
    exact (p52gDatar_counter_initial ε p₀ M).2
  · have hpos : 0 < counterOutgoing p₀ M V₀ := mul_pos hp₀ (Real.exp_pos _)
    rw [(hode V₀ ⟨hV₀.le,le_rfl⟩).1,abs_of_pos hpos]
    have hb := mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hε (w+1))
    dsimp [counterOutgoing,p₀] at hb ⊢
    nlinarith [hb]

end CriticalCollapse.P52gData
