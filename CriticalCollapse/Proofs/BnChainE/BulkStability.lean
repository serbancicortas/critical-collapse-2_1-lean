module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BND-BULK, exponential kernel estimate
: the source Bielecki integral is
bounded by N exp(A t)/A, independently of the segment length. -/
theorem bndBulk_exp_integral {A N t l : ℝ} (hA : 0 < A) (hN : 0 ≤ N)
    (hl : 0 ≤ l) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 l))
    (hbound : ∀ s ∈ Icc 0 l, g s ≤ N*Real.exp (A*(t-s))) :
    (∫ s in (0 : ℝ)..l, g s) ≤ N*Real.exp (A*t)/A := by
  have hc : Continuous (fun s : ℝ => N*Real.exp (A*(t-s))) := by fun_prop
  have hi : (∫ s in (0 : ℝ)..l, g s) ≤ (∫ s in (0 : ℝ)..l, N*Real.exp (A*(t-s))) :=
    intervalIntegral.integral_mono_on hl
    (hg.intervalIntegrable_of_Icc hl) (hc.intervalIntegrable 0 l) hbound
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => -(N*Real.exp (A*(t-s)))/A)
      (N*Real.exp (A*(t-s))) s := by
    have hh := (((((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul A).exp).const_mul N).neg.div_const A
    have hh' : HasDerivAt (fun x : ℝ => -(N*Real.exp (A*(t-x)))/A)
        (-(N*(Real.exp (A*(t-s))*(A*(0-1))))/A) s := hh
    convert hh' using 1
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 l)
  apply hi.trans
  rw [he]
  simp only [sub_zero,neg_div,sub_neg_eq_add]
  have hn : 0 ≤ N*Real.exp (A*(t-l))/A := by positivity
  linarith

/-- Graph node BND-BULK, weighted supremum absorption
: the three integrated component
estimates imply the exact source constant 6 beta exp(A T0), with
A=2(2L+1). The error is the source l1 sum of all W components;
the integral estimates are the analytic output of the order-two
system on a bootstrap slice, not a replacement for that system. -/
theorem bndBulk_bielecki
    {P : Set (ℝ × ℝ)} {τ e : ℝ × ℝ → ℝ} {L β T₀ : ℝ}
    (hP : IsCompact P) (hτ : ContinuousOn τ P) (he : ContinuousOn e P)
    (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hen : ∀ p ∈ P, 0 ≤ e p) (hτ0 : ∀ p ∈ P, 0 ≤ τ p)
    (hτT : ∀ p ∈ P, τ p ≤ T₀)
    (hintegrated : ∀ N ≥ 0,
      (∀ p ∈ P, Real.exp (-(2*(2*L+1))*τ p)*e p ≤ N) →
      ∀ p ∈ P, e p ≤ 3*β+(2*L+1)*N*Real.exp ((2*(2*L+1))*τ p)/(2*(2*L+1))) :
    ∀ p ∈ P, e p ≤ 6*β*Real.exp ((2*(2*L+1))*T₀) := by
  by_cases hne : P.Nonempty
  · let A := 2*(2*L+1)
    have hA : 0 < A := by dsimp [A]; positivity
    have hw : ContinuousOn (fun p => Real.exp (-A*τ p)*e p) P := by
      have ht : ContinuousOn (fun p => -A*τ p) P := continuousOn_const.mul hτ
      exact (Real.continuous_exp.comp_continuousOn ht).mul he
    obtain ⟨p₀,hp₀,hmax⟩ := hP.exists_isMaxOn hne hw
    let N := Real.exp (-A*τ p₀)*e p₀
    have hN : 0 ≤ N := mul_nonneg (Real.exp_pos _).le (hen p₀ hp₀)
    have hNb : ∀ p ∈ P, Real.exp (-A*τ p)*e p ≤ N := hmax
    have hraw (p : ℝ × ℝ) (hp : p ∈ P) : e p ≤ N*Real.exp (A*τ p) := by
      have hid : Real.exp (A*τ p)*Real.exp (-A*τ p) = 1 := by
        rw [← Real.exp_add, show A*τ p+-A*τ p=0 by ring, Real.exp_zero]
      calc
        e p = (Real.exp (A*τ p)*Real.exp (-A*τ p))*e p := by rw [hid,one_mul]
        _ = Real.exp (A*τ p)*(Real.exp (-A*τ p)*e p) := mul_assoc _ _ _
        _ ≤ Real.exp (A*τ p)*N := mul_le_mul_of_nonneg_left (hNb p hp) (Real.exp_pos _).le
        _ = N*Real.exp (A*τ p) := mul_comm _ _
    have hmain := hintegrated N hN hNb p₀ hp₀
    have hexp : Real.exp (-A*τ p₀) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [hτ0 p₀ hp₀])
    have hprod : Real.exp (-A*τ p₀)*Real.exp (A*τ p₀) = 1 := by
      rw [← Real.exp_add, show -A*τ p₀+A*τ p₀=0 by ring, Real.exp_zero]
    have hmult := mul_le_mul_of_nonneg_left hmain (Real.exp_pos (-A*τ p₀)).le
    have heq : Real.exp (-A*τ p₀)*
        (3*β+(2*L+1)*N*Real.exp (A*τ p₀)/A) =
        3*β*Real.exp (-A*τ p₀)+N/2 := by
      have hneA : 2*L+1 ≠ 0 := by positivity
      have hfrac : (2*L+1)*N*Real.exp (A*τ p₀)/A = N*Real.exp (A*τ p₀)/2 := by
        dsimp [A]
        field_simp
      rw [hfrac,mul_add]
      have heq : Real.exp (-A*τ p₀)*(N*Real.exp (A*τ p₀)/2)=N/2 := by
        calc
          _ = N*(Real.exp (-A*τ p₀)*Real.exp (A*τ p₀))/2 := by ring
          _ = N/2 := by rw [hprod,mul_one]
      rw [heq]
      ring
    change N ≤ Real.exp (-A*τ p₀)*
      (3*β+(2*L+1)*N*Real.exp (A*τ p₀)/A) at hmult
    rw [heq] at hmult
    have hN6 : N ≤ 6*β := by nlinarith
    intro p hp
    calc
      e p ≤ N*Real.exp (A*τ p) := hraw p hp
      _ ≤ (6*β)*Real.exp (A*T₀) := mul_le_mul hN6
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτT p hp) hA.le))
        (Real.exp_pos _).le (by positivity)
  · exact fun p hp => False.elim (hne ⟨p,hp⟩)

/-- Graph node BND-BULK, integral-to-weighted stability
: the actual three characteristic
integral inequalities give the factor-six estimate. The weighted
supremum inequality is derived here from the exponential kernels;
it is not an additional premise. The two characteristic paths
decrease the source time by exactly their integration parameter. -/
theorem bndBulk_from_integrals
    {P : Set (ℝ × ℝ)} {τ e : ℝ × ℝ → ℝ} {L β T₀ : ℝ}
    {lenH lenV : ℝ × ℝ → ℝ}
    {pathH pathV : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hP : IsCompact P) (hτ : ContinuousOn τ P) (he : ContinuousOn e P)
    (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hen : ∀ p ∈ P, 0 ≤ e p) (hτ0 : ∀ p ∈ P, 0 ≤ τ p)
    (hτT : ∀ p ∈ P, τ p ≤ T₀)
    (hH : ∀ p ∈ P, 0 ≤ lenH p ∧ ContinuousOn (pathH p) (Icc 0 (lenH p)) ∧
      MapsTo (pathH p) (Icc 0 (lenH p)) P ∧
      ∀ s ∈ Icc 0 (lenH p), τ (pathH p s)=τ p-s)
    (hV : ∀ p ∈ P, 0 ≤ lenV p ∧ ContinuousOn (pathV p) (Icc 0 (lenV p)) ∧
      MapsTo (pathV p) (Icc 0 (lenV p)) P ∧
      ∀ s ∈ Icc 0 (lenV p), τ (pathV p s)=τ p-s)
    (hint : ∀ p ∈ P, e p ≤ 3*β+
      L*(∫ s in (0 : ℝ)..lenH p, e (pathH p s))+
      L*(∫ s in (0 : ℝ)..lenV p, e (pathV p s))+
        (∫ s in (0 : ℝ)..lenH p, e (pathH p s))) :
    ∀ p ∈ P, e p ≤ 6*β*Real.exp ((2*(2*L+1))*T₀) := by
  apply bndBulk_bielecki hP hτ he hL hβ hen hτ0 hτT
  intro N hN hNb p hp
  let A := 2*(2*L+1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hraw (q : ℝ × ℝ) (hq : q ∈ P) : e q ≤ N*Real.exp (A*τ q) := by
    have hid : Real.exp (A*τ q)*Real.exp (-A*τ q)=1 := by
      rw [← Real.exp_add,show A*τ q+-A*τ q=0 by ring,Real.exp_zero]
    calc
      e q = Real.exp (A*τ q)*(Real.exp (-A*τ q)*e q) := by rw [← mul_assoc,hid,one_mul]
      _ ≤ Real.exp (A*τ q)*N := mul_le_mul_of_nonneg_left (hNb q hq) (Real.exp_pos _).le
      _ = N*Real.exp (A*τ q) := mul_comm _ _
  obtain ⟨hlH,hcH,hmH,htH⟩ := hH p hp
  obtain ⟨hlV,hcV,hmV,htV⟩ := hV p hp
  have hh : (∫ s in (0 : ℝ)..lenH p, e (pathH p s)) ≤ N*Real.exp (A*τ p)/A := by
    apply bndBulk_exp_integral hA hN hlH (he.comp hcH hmH)
    intro s hs
    simpa only [Function.comp_apply,htH s hs] using hraw _ (hmH hs)
  have hv : (∫ s in (0 : ℝ)..lenV p, e (pathV p s)) ≤ N*Real.exp (A*τ p)/A := by
    apply bndBulk_exp_integral hA hN hlV (he.comp hcV hmV)
    intro s hs
    simpa only [Function.comp_apply,htV s hs] using hraw _ (hmV hs)
  apply (hint p hp).trans
  calc
    _ ≤ 3*β+L*(N*Real.exp (A*τ p)/A)+L*(N*Real.exp (A*τ p)/A)+
        N*Real.exp (A*τ p)/A := by gcongr
    _ = 3*β+(2*L+1)*N*Real.exp ((2*(2*L+1))*τ p)/(2*(2*L+1)) := by
      dsimp [A]
      ring

/-- The bulk time used in. -/
def bndBulkTime (uL uTop : ℝ) (p : ℝ × ℝ) : ℝ := uTop-p.1+p.2-uL

/-- The bulk polygon P_k of. -/
def bndBulkDomain (uL uTop X δ : ℝ) : Set (ℝ × ℝ) :=
  {p | uL ≤ p.1 ∧ p.1 ≤ uTop ∧ p.1+δ/2 ≤ p.2 ∧ p.2 ≤ X}

/-- Graph node BND-BULK, source time-slice projection
. In the max norm on the null
coordinate pair, the projected point is at distance tau(p)-t. -/
theorem bndBulk_time_projection {uL uTop X δ t : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ bndBulkDomain uL uTop X δ)
    (ht : uTop+δ/2-uL ≤ t) (hpt : t ≤ bndBulkTime uL uTop p) :
    ∃ q ∈ bndBulkDomain uL uTop X δ,
      bndBulkTime uL uTop q ≤ t ∧ dist p q ≤ bndBulkTime uL uTop p-t := by
  let q : ℝ × ℝ := (p.1,p.1+t-uTop+uL)
  have hq : q ∈ bndBulkDomain uL uTop X δ := by
    dsimp [bndBulkDomain,bndBulkTime,q] at *
    exact ⟨hp.1,hp.2.1,by linarith,by linarith [hp.2.2.2]⟩
  refine ⟨q,hq,by dsimp [bndBulkTime,q]; linarith,?_⟩
  rw [Prod.dist_eq]
  rw [max_le_iff]
  constructor
  · simpa only [q,dist_self] using sub_nonneg.mpr hpt
  · change |p.2-(p.1+t-uTop+uL)| ≤ _
    rw [abs_of_nonneg (by dsimp [bndBulkTime] at hpt; linarith)]
    dsimp [bndBulkTime]
    linarith

/-- Graph node BND-BULK, compact bootstrap closure
: improvement from 1 to 1/2 on
each closed past slice and the explicit source projection propagate
the improved bound across the entire compact polygon. The
uniform-continuity step size may depend on the compared member. -/
theorem bndBulk_bootstrap
    {P : Set (ℝ × ℝ)} {τ Q : ℝ × ℝ → ℝ} {tI T₀ : ℝ}
    (hP : IsCompact P) (hQ : ContinuousOn Q P)
    (hT : ∀ p ∈ P, τ p ≤ T₀)
    (hproject : ∀ p ∈ P, ∀ t ≥ tI, t ≤ τ p →
      ∃ q ∈ P, τ q ≤ t ∧ dist p q ≤ τ p-t)
    (hstart : ∀ p ∈ P, τ p ≤ tI → Q p ≤ 1/2)
    (himprove : ∀ t ≥ tI,
      (∀ p ∈ P, τ p ≤ t → Q p ≤ 1) →
      ∀ p ∈ P, τ p ≤ t → Q p ≤ 1/2) :
    ∀ p ∈ P, Q p ≤ 1/2 := by
  obtain ⟨ρ,hρ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hP.uniformContinuousOn_of_continuous hQ) (1/2) (by norm_num)
  let step := ρ/2
  have hstep : 0 < step := by positivity
  have hind : ∀ n : ℕ, ∀ p ∈ P, τ p ≤ tI+n*step → Q p ≤ 1/2 := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using hstart
    | succ n ih =>
      simp only [Nat.cast_add,Nat.cast_one]
      have hn : 0 ≤ (n:ℝ)*step := mul_nonneg (Nat.cast_nonneg n) hstep.le
      apply himprove (tI+((n:ℝ)+1)*step) (by nlinarith)
      intro p hp hτ
      by_cases hprev : τ p ≤ tI+n*step
      · exact (ih p hp hprev).trans (by norm_num)
      · obtain ⟨q,hq,hτq,hd⟩ := hproject p hp (tI+n*step)
          (by linarith) (le_of_not_ge hprev)
        have hdist : dist p q < ρ := by
          dsimp [step] at *
          linarith
        have hclose := hmod q hq p hp (by simpa only [dist_comm] using hdist)
        have hdiff : Q p-Q q < 1/2 := by
          exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq,abs_sub_comm] using hclose)
        linarith [ih q hq hτq]
  obtain ⟨N,hN⟩ := exists_nat_gt ((T₀-tI)/step)
  have htime : T₀ ≤ tI+N*step := by
    have hh := (div_lt_iff₀ hstep).mp hN
    linarith
  exact fun p hp => hind N p hp ((hT p hp).trans htime)

end CriticalCollapse.BnChainE
