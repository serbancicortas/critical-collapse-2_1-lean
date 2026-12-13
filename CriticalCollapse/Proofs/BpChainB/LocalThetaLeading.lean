module

public import CriticalCollapse.Proofs.BpChainB.LocalLinearisation
public import CriticalCollapse.Proofs.BpChainB.LocalConeBounds

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC(c,d),: the actual scalar
difference has its prescribed leading term, both with b_lambda(u,v) and with
the background b(u,0). The full exact-representations conclusion is retained;
the background-cone agreement and all remainder bounds are derived. -/
theorem bpPertLoc_theta_leading_of_inputs {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {p : ℕ} {L u0 uTop vTop rho lam : ℝ}
    (hL : 0 < L)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hu : u0 ≤ uTop) (hvTop : 0 ≤ vTop) (hrho : 0 < rho)
    (hKD : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ D)
    (hKE : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ E)
    (hrvl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < partialV D rl q)
    (hrv0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < partialV E r0 q)
    (hrl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, rho ≤ rl q)
    (hr0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, rho ≤ r0 q) :
    let R := Icc u0 uTop ×ˢ Icc 0 vTop
    let g0 := renormLapse E O0 r0
    let gl := renormLapse D Ol rl
    let theta0 := renormDvPhi E r0 phi0
    let thetal := renormDvPhi D rl phil
    let bl := coneB L u0 D Ol rl
    ∀ (hBPExact : (∀ q ∈ R,
      thetal q - theta0 q = Real.exp (bl q) *
        (lam * q.2 ^ p + ∫ t in u0..q.1, perturbationError L E D O0 r0 phi0 Ol rl phil (t,q.2) * Real.exp (-bl (t,q.2))) ∧
      partialV D rl q / partialV E r0 q = Real.exp (-(L / 2) * ∫ t in u0..q.1,
        (rl (t,q.2) * gl (t,q.2) - r0 (t,q.2) * g0 (t,q.2))) ∧
      rl q - r0 q = (∫ t in (0 : ℝ)..q.2, (partialV D rl (q.1,t) - partialV E r0 (q.1,t))) ∧
      Real.log (gl q) - Real.log (g0 q) = (∫ t in (0 : ℝ)..q.2,
        (thetal (q.1,t) ^ 2 * partialV D rl (q.1,t) - theta0 (q.1,t) ^ 2 * partialV E r0 (q.1,t))) ∧
      partialU D rl q - partialU E r0 q = (∫ t in (0 : ℝ)..q.2,
        (-(L / 2) * rl (q.1,t) * gl (q.1,t) * partialV D rl (q.1,t) -
          (-(L / 2) * r0 (q.1,t) * g0 (q.1,t) * partialV E r0 (q.1,t)))) ∧
      Real.sqrt (rl q) * partialU D phil q - Real.sqrt (r0 q) * partialU E phi0 q =
        -(∫ t in (0 : ℝ)..q.2, (partialU D rl (q.1,t) * partialV D rl (q.1,t) * thetal (q.1,t) / (2 * rl (q.1,t)) -
          partialU E r0 (q.1,t) * partialV E r0 (q.1,t) * theta0 (q.1,t) / (2 * r0 (q.1,t))))) ∧
      ∀ v ∈ Icc 0 vTop, rl (u0,v) - r0 (u0,v) = 0 ∧
        partialV D rl (u0,v) - partialV E r0 (u0,v) = 0 ∧ thetal (u0,v) - theta0 (u0,v) = lam * v ^ p),
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ R,
      |thetal q-theta0 q-Real.exp (bl q)*lam*q.2^p| ≤ C*|lam| *q.2^(p+1) ∧
      |thetal q-theta0 q-Real.exp (coneB L u0 E O0 r0 (q.1,0))*lam*q.2^p| ≤ C*|lam| *q.2^(p+1) := by
  dsimp only
  intro hBPExact
  let R := Icc u0 uTop ×ˢ Icc 0 vTop
  let Z := localZ u0 uTop E D O0 r0 phi0 Ol rl phil
  let bl := coneB L u0 D Ol rl
  obtain ⟨G,hG,hErr,hGr⟩ := bpPertLoc_gronwallLinearisation_of_inputs hL hl hb hu hvTop hrho hKD hKE hrvl hrv0 hrl hr0 hBPExact
  obtain ⟨B,hB,hbounds⟩ := local_cone_bounds hL.le hl hu hvTop hKD hrvl
    (fun q hq => hrho.le.trans (hrl q hq))
  obtain ⟨Cb,hCb,hExpLip⟩ := local_cone_expansion hL.le hl hu hvTop hKD hrvl
    (fun q hq => hrho.le.trans (hrl q hq))
  let H := G*Real.exp (G*vTop)
  let C0 := Real.exp B*(uTop-u0)*G*H
  have hC0 : 0 ≤ C0 := by dsimp [C0,H]; positivity
  have hZ : ∀ v ∈ Icc 0 vTop, Z v ≤ H*|lam| *v^(p+1) := by
    intro v hv
    have hv0 := hv.1
    have hh := (hGr v hv).2.2.1
    have hdiv := div_le_self (show 0 ≤ G*|lam| *v^(p+1)*Real.exp (G*v) by positivity)
      (show (1 : ℝ) ≤ (p : ℝ)+1 by exact le_add_of_nonneg_left (Nat.cast_nonneg p))
    have hexp := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hG.le))
      (show 0 ≤ G*|lam| *v^(p+1) by positivity)
    dsimp only [H]
    nlinarith only [hh,hdiv,hexp]
  have hzero : ∀ u ∈ Icc u0 uTop, bl (u,0) = coneB L u0 E O0 r0 (u,0) := by
    intro u hu'
    unfold bl coneB
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc u0 u := ⟨(uIcc_of_le hu'.1 ▸ ht).1,(uIcc_of_le hu'.1 ▸ ht).2⟩
    have hqt : (t,(0 : ℝ)) ∈ R := ⟨⟨ht'.1,ht'.2.trans hu'.2⟩,le_rfl,hvTop⟩
    have hh := hBPExact.1 _ hqt
    have hr : rl (t,0) = r0 (t,0) := by
      have hh' := hh.2.2.1
      simpa only [intervalIntegral.integral_same,sub_eq_zero] using hh'
    have hglog : Real.log (renormLapse D Ol rl (t,0)) = Real.log (renormLapse E O0 r0 (t,0)) := by
      have hh' := hh.2.2.2.1
      simpa only [intervalIntegral.integral_same,sub_eq_zero] using hh'
    have hg : renormLapse D Ol rl (t,0) = renormLapse E O0 r0 (t,0) :=
      Real.log_injOn_pos
        (div_pos (hl.2.2.2.2.2.1 _ (hKD hqt)) (hrvl _ hqt))
        (div_pos (hb.2.2.2.2.2.1 _ (hKE hqt)) (hrv0 _ hqt)) hglog
    change (L/2)*rl (t,0)*renormLapse D Ol rl (t,0) = (L/2)*r0 (t,0)*renormLapse E O0 r0 (t,0)
    rw [hr,hg]
  refine ⟨C0+Cb,by positivity,?_⟩
  intro q hq
  have hvq := hq.2.1
  have hsub : ∀ t ∈ Icc u0 q.1, (t,q.2) ∈ R := fun t ht =>
    ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hq.2⟩
  have hmax := bpPertLoc_maxima hl hb hu hKD hKE (fun q hq => (hrvl q hq).ne') (fun q hq => (hrv0 q hq).ne')
  have hZ0 : 0 ≤ Z q.2 := (hmax.2.2 q.2 hq.2).1.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u0) (b := q.1)
    (f := fun t => perturbationError L E D O0 r0 phi0 Ol rl phil (t,q.2)*Real.exp (-bl (t,q.2)))
    (C := G*Z q.2) (fun t ht => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hq.1.1)] at hi
    have hlen := mul_le_mul_of_nonneg_left (sub_le_sub_right hq.1.2 u0) (show 0 ≤ G*Z q.2 by positivity)
    have hZ' := mul_le_mul_of_nonneg_left (hZ q.2 hq.2) (show 0 ≤ (uTop-u0)*G by positivity)
    have hrem : |renormDvPhi D rl phil q-renormDvPhi E r0 phi0 q-Real.exp (bl q)*lam*q.2^p| ≤
        C0*|lam| *q.2^(p+1) := by
      rw [(hBPExact.1 q hq).1]
      have heq : Real.exp (bl q)*(lam*q.2^p+
          ∫ t in u0..q.1, perturbationError L E D O0 r0 phi0 Ol rl phil (t,q.2)*Real.exp (-bl (t,q.2)))-Real.exp (bl q)*lam*q.2^p =
          Real.exp (bl q)*(∫ t in u0..q.1, perturbationError L E D O0 r0 phi0 Ol rl phil (t,q.2)*Real.exp (-bl (t,q.2))) := by ring
      rw [heq,abs_mul,abs_of_pos (Real.exp_pos _)]
      have hh : |∫ t in u0..q.1, perturbationError L E D O0 r0 phi0 Ol rl phil (t,q.2)*Real.exp (-bl (t,q.2))| ≤
          (uTop-u0)*G*H*|lam| *q.2^(p+1) := by nlinarith only [hi,hlen,hZ']
      have hh' := mul_le_mul (Real.exp_le_exp.mpr (hbounds q hq).2) hh (abs_nonneg _) (Real.exp_pos B).le
      dsimp only [C0]
      nlinarith only [hh']
    have hrem' : |renormDvPhi D rl phil q-renormDvPhi E r0 phi0 q-Real.exp (coneB L u0 E O0 r0 (q.1,0))*lam*q.2^p| ≤
        (C0+Cb)*|lam| *q.2^(p+1) := by
      have heq : renormDvPhi D rl phil q-renormDvPhi E r0 phi0 q-Real.exp (coneB L u0 E O0 r0 (q.1,0))*lam*q.2^p =
        (renormDvPhi D rl phil q-renormDvPhi E r0 phi0 q-Real.exp (bl q)*lam*q.2^p)+
        (Real.exp (bl q)-Real.exp (coneB L u0 E O0 r0 (q.1,0)))*lam*q.2^p := by ring
      rw [heq]
      have hh := abs_add_le (renormDvPhi D rl phil q-renormDvPhi E r0 phi0 q-Real.exp (bl q)*lam*q.2^p)
        ((Real.exp (bl q)-Real.exp (coneB L u0 E O0 r0 (q.1,0)))*lam*q.2^p)
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hq.2.1 _)] at hh
      have hh' := hExpLip q hq
      change |Real.exp (bl q)-Real.exp (bl (q.1,0))| ≤ Cb*q.2 at hh'
      rw [hzero q.1 hq.1] at hh'
      have hm := mul_le_mul_of_nonneg_right hh' (show 0 ≤ |lam| *q.2^p by positivity)
      rw [pow_succ] at hrem ⊢
      nlinarith only [hh,hrem,hm]
    refine ⟨?_,hrem'⟩
    exact hrem.trans (by nlinarith only [mul_nonneg hCb.le (show 0 ≤ |lam| *q.2^(p+1) by positivity)])
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have ht' : t ∈ Icc u0 q.1 := ⟨(uIoc_of_le hq.1.1 ▸ ht).1.le,(uIoc_of_le hq.1.1 ▸ ht).2⟩
    have hh := hErr _ (hsub t ht')
    have he : Real.exp (-bl (t,q.2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hbounds _ (hsub t ht')).1)
    simpa only [mul_one] using mul_le_mul hh he (Real.exp_pos _).le (show 0 ≤ G*Z q.2 by positivity)

end CriticalCollapse.BpChainB
