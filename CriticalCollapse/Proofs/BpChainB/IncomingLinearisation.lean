module

public import CriticalCollapse.Proofs.BpChainB.LinearisationAlgebra
public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC#gronwall-linearisation,:
the incoming representations give X <= C (|lambda| v^p + Z), uniformly on K.
The Err bound is proved internally from the compact fields, and the complete
exact-representations predecessor is retained, including its unused clauses. -/
theorem bpPertLoc_incoming_linearisation {D E : Set (ℝ × ℝ)}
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
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Icc 0 vTop,
      localX u0 uTop E D r0 phi0 rl phil v ≤
        C * (|lam| * v ^ p + localZ u0 uTop E D O0 r0 phi0 Ol rl phil v) := by
  dsimp only
  intro hBPExact
  let K := Icc u0 uTop ×ˢ Icc 0 vTop
  let X := localX u0 uTop E D r0 phi0 rl phil
  let Z := localZ u0 uTop E D O0 r0 phi0 Ol rl phil
  have hmax := bpPertLoc_maxima hl hb hu hKD hKE
    (fun q hq => (hrvl q hq).ne') (fun q hq => (hrv0 q hq).ne')
  obtain ⟨CE,hCE,hErr⟩ := bpPertLoc_error_linearisation hl hb hu hvTop hrho hKD hKE
    (fun q hq => (hrvl q hq).ne') (fun q hq => (hrv0 q hq).ne') hrl hr0
  have hrcL := hl.2.2.2.1.continuousOn.mono hKD
  have hrc0 := hb.2.2.2.1.continuousOn.mono hKE
  have hgcL := gamma_continuousOn hl hKD (fun q hq => (hrvl q hq).ne')
  have hgc0 := gamma_continuousOn hb hKE (fun q hq => (hrv0 q hq).ne')
  have htc0 := theta_continuousOn hb hKE (fun q hq => (hrv0 q hq).ne')
  have hpcL := (DoubleNull.contDiffOn_partialU (n := 1) hl.2.2.2.2.1 hl.2.1).continuousOn.mono hKD
  have hpc0 := (DoubleNull.contDiffOn_partialU (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.mono hKE
  have hvc0 := (DoubleNull.contDiffOn_partialV (n := 1) (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.mono hKE
  let H := fun q : ℝ × ℝ => |rl q| + |r0 q| + |renormLapse D Ol rl q| + |renormLapse E O0 r0 q| + |partialV E r0 q|
  have hHC : ContinuousOn H K := ((((hrcL.abs).add hrc0.abs).add hgcL.abs).add hgc0.abs).add hvc0.abs
  obtain ⟨B0,hB0⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hHC
  let B := max 1 B0
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hbound : ∀ q ∈ K, H q ≤ B := fun q hq => (hB0 (mem_image_of_mem _ hq)).trans (le_max_right _ _)
  have hb0 : ∀ q ∈ K, |rl q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (partialV E r0 q)]
  have hb1 : ∀ q ∈ K, |r0 q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (partialV E r0 q)]
  have hb2 : ∀ q ∈ K, |renormLapse D Ol rl q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (partialV E r0 q)]
  have hb3 : ∀ q ∈ K, |renormLapse E O0 r0 q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (partialV E r0 q)]
  have hb4 : ∀ q ∈ K, |partialV E r0 q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q)]
  obtain ⟨N0,hN0⟩ := isCompact_Icc.bddAbove_image hmax.2.1
  let N := max 1 N0
  have hN : 0 ≤ N := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hNZ : ∀ v ∈ Icc 0 vTop, Z v ≤ N := fun v hv =>
    (hN0 (mem_image_of_mem _ hv)).trans (le_max_right _ _)
  let W := uTop-u0
  have hW : 0 ≤ W := sub_nonneg.mpr hu
  let M := (L/2)*B^2*W
  let CA := (L/2)*B*W
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hCA : 0 ≤ CA := by dsimp [CA]; positivity
  let C := 1 + Real.exp M + Real.exp M*W*CE + B*Real.exp (CA*N)*CA
  have hC : 0 < C := by dsimp [C]; positivity
  have hbl : ∀ q ∈ K, 0 ≤ coneB L u0 D Ol rl q ∧ coneB L u0 D Ol rl q ≤ M := by
    intro q hq
    have hseg : ∀ t ∈ Icc u0 q.1, (t,q.2) ∈ K := fun t ht => ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hq.2⟩
    have hc := ((hrcL.const_mul (L/2)).mul hgcL).comp
      (continuous_id.prodMk continuous_const).continuousOn hseg
    have hnon : ∀ t ∈ Icc u0 q.1, 0 ≤ (L/2)*rl (t,q.2)*renormLapse D Ol rl (t,q.2) := by
      intro t ht
      have hk := hseg t ht
      have hg := div_pos (hl.2.2.2.2.2.1 _ (hKD hk)) (hrvl _ hk)
      exact mul_nonneg (mul_nonneg (by positivity) (hrho.trans_le (hrl _ hk)).le) hg.le
    refine ⟨intervalIntegral.integral_nonneg hq.1.1 hnon,?_⟩
    have hi := intervalIntegral.integral_mono_on hq.1.1
      (hc.intervalIntegrable_of_Icc (μ := volume) hq.1.1)
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hq.1.1)
      (fun t ht => show (L/2)*rl (t,q.2)*renormLapse D Ol rl (t,q.2) ≤ (L/2)*B^2 by
        have hh := mul_le_mul (hb0 _ (hseg t ht)) (hb2 _ (hseg t ht)) (abs_nonneg _) hB
        have ha := (le_abs_self (rl (t,q.2)*renormLapse D Ol rl (t,q.2))).trans (by simpa only [abs_mul,pow_two] using hh)
        nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ L/2 by positivity)])
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hi
    exact hi.trans (by dsimp [M,W]; nlinarith only [mul_le_mul_of_nonneg_right hq.1.2 (show 0 ≤ L/2*B^2 by positivity)])
  refine ⟨C,hC,?_⟩
  intro v hv
  have hZ0 : 0 ≤ Z v := (hmax.2.2 v hv).1.2
  have hF0 : 0 ≤ |lam| *v^p := mul_nonneg (abs_nonneg _) (pow_nonneg hv.1 _)
  have hpoint : ∀ u ∈ Icc u0 uTop,
      |renormDvPhi D rl phil (u,v)-renormDvPhi E r0 phi0 (u,v)|+
        |partialV D rl (u,v)-partialV E r0 (u,v)| ≤ C*(|lam| *v^p+Z v) := by
    intro u hu'
    have hq : (u,v) ∈ K := ⟨hu',hv⟩
    have hseg : ∀ t ∈ Icc u0 u, (t,v) ∈ K := fun t ht => ⟨⟨ht.1,ht.2.trans hu'.2⟩,hv⟩
    have htrace : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F K →
        ContinuousOn (fun t => F (t,v)) (Icc u0 u) := fun h =>
      h.comp (continuous_id.prodMk continuous_const).continuousOn hseg
    have hrg := htrace ((hrcL.mul hgcL).sub (hrc0.mul hgc0))
    have hdiff : |∫ t in u0..u, (rl (t,v)*renormLapse D Ol rl (t,v)-r0 (t,v)*renormLapse E O0 r0 (t,v))| ≤ W*B*Z v := by
      have hi := abs_integral_le_weight (c := B*Z v) (g := fun _ => 1) hu'.1 hrg continuousOn_const (fun t ht => ?_)
      · simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one,Pi.mul_apply,Pi.sub_apply] at hi
        calc
          _ ≤ B*Z v*(u-u0) := hi
          _ ≤ W*B*Z v := by dsimp [W]; nlinarith only [mul_le_mul_of_nonneg_left hu'.2 (show 0 ≤ B*Z v by positivity)]
      · have hm := ((hmax.2.2 v hv).2 t (hseg t ht).1).2
        have hh := product_difference_le (hb2 _ (hseg t ht)) (hb1 _ (hseg t ht))
          (a := rl (t,v)) (d := renormLapse E O0 r0 (t,v))
        have hs : |rl (t,v)-r0 (t,v)|+|renormLapse D Ol rl (t,v)-renormLapse E O0 r0 (t,v)| ≤ Z v := by
          linarith only [hm,abs_nonneg (partialU D rl (t,v)-partialU E r0 (t,v)),
            abs_nonneg (Real.sqrt (rl (t,v))*partialU D phil (t,v)-Real.sqrt (r0 (t,v))*partialU E phi0 (t,v))]
        simpa only [mul_one,Pi.mul_apply,Pi.sub_apply] using hh.trans (mul_le_mul_of_nonneg_left hs hB)
    let A := -(L/2)*∫ t in u0..u, (rl (t,v)*renormLapse D Ol rl (t,v)-r0 (t,v)*renormLapse E O0 r0 (t,v))
    have hA : |A| ≤ CA*Z v := by
      dsimp only [A]
      rw [abs_mul,abs_neg,abs_div,abs_of_pos hL,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hh := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ L/2 by positivity)
      simpa only [CA,mul_assoc,mul_comm W B] using hh
    have hAM : A ≤ CA*N := (le_abs_self _).trans (hA.trans (mul_le_mul_of_nonneg_left (hNZ v hv) hCA))
    have hdv : |partialV D rl (u,v)-partialV E r0 (u,v)| ≤ B*Real.exp (CA*N)*CA*Z v := by
      have he := exp_difference_le A 0
      simp only [Real.exp_zero,sub_zero] at he
      have hm : max (Real.exp A) 1 ≤ Real.exp (CA*N) :=
        max_le (Real.exp_le_exp.mpr hAM) (Real.one_le_exp (by positivity))
      have hh := he.trans (mul_le_mul hm hA (abs_nonneg _) (Real.exp_pos _).le)
      have hr2 := (hBPExact.1 (u,v) hq).2.1
      have hid : partialV D rl (u,v)-partialV E r0 (u,v) = partialV E r0 (u,v)*(Real.exp A-1) := by
        have ht := (div_eq_iff (hrv0 _ hq).ne').mp hr2
        dsimp only [A]
        nlinarith only [ht]
      rw [hid,abs_mul]
      have hm' := mul_le_mul (hb4 _ hq) hh (abs_nonneg _) hB
      simpa only [mul_assoc] using hm'
    have hec : ContinuousOn (fun t => perturbationError L E D O0 r0 phi0 Ol rl phil (t,v)) (Icc u0 u) := by
      apply htrace
      exact (((continuousOn_const.mul ((hrcL.mul hgcL).sub (hrc0.mul hgc0))).mul htc0).sub
        (continuousOn_const.mul (((hrcL.sqrt.inv₀ (fun q hq => (Real.sqrt_pos.2 (hrho.trans_le (hrl _ hq))).ne')).mul hpcL).sub
          ((hrc0.sqrt.inv₀ (fun q hq => (Real.sqrt_pos.2 (hrho.trans_le (hr0 _ hq))).ne')).mul hpc0))))
    have hbc : ContinuousOn (fun t => coneB L u0 D Ol rl (t,v)) (Icc u0 u) := by
      change ContinuousOn (fun t => ∫ z in u0..t, (L/2)*rl (z,v)*renormLapse D Ol rl (z,v)) (Icc u0 u)
      exact Ext.continuousOn_primitive_Icc hu'.1 (htrace ((hrcL.const_mul (L/2)).mul hgcL))
    have hi : |∫ t in u0..u, perturbationError L E D O0 r0 phi0 Ol rl phil (t,v)*Real.exp (-coneB L u0 D Ol rl (t,v))| ≤ W*CE*Z v := by
      have hh := abs_integral_le_weight (c := CE*Z v) (g := fun _ => 1) hu'.1 (hec.mul hbc.neg.rexp) continuousOn_const (fun t ht => ?_)
      · simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one,Pi.mul_apply] at hh
        exact hh.trans (by dsimp [W]; nlinarith only [mul_le_mul_of_nonneg_left hu'.2 (show 0 ≤ CE*Z v by positivity)])
      · dsimp only [Pi.mul_apply]
        rw [abs_mul,abs_of_pos (Real.exp_pos _)]
        have hbexp : Real.exp (-coneB L u0 D Ol rl (t,v)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hbl _ (hseg t ht)).1)
        simpa only [Z,mul_one,Pi.neg_apply] using (mul_le_mul (hErr _ (hseg t ht)) hbexp (Real.exp_pos _).le (by positivity))
    have htheta : |renormDvPhi D rl phil (u,v)-renormDvPhi E r0 phi0 (u,v)| ≤
        Real.exp M*(|lam| *v^p+W*CE*Z v) := by
      rw [(hBPExact.1 (u,v) hq).1,abs_mul,abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul (Real.exp_le_exp.mpr (hbl _ hq).2) ?_ (abs_nonneg _) (Real.exp_pos _).le
      exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul,abs_pow,abs_of_nonneg hv.1]) hi)
    have ht := add_le_add htheta hdv
    have hrem1 := mul_nonneg (show 0 ≤ 1+Real.exp M*W*CE+B*Real.exp (CA*N)*CA by positivity) hF0
    have hrem2 := mul_nonneg (show 0 ≤ 1+Real.exp M by positivity) hZ0
    dsimp only [C]
    nlinarith only [ht,hrem1,hrem2]
  apply csSup_le
  · exact ⟨_,mem_image_of_mem _ (show u0 ∈ Icc u0 uTop from ⟨le_rfl,hu⟩)⟩
  · rintro x ⟨u,hu',rfl⟩
    exact hpoint u hu'

end CriticalCollapse.BpChainB
