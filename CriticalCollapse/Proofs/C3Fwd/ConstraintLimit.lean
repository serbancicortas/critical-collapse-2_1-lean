module

public import CriticalCollapse.Proofs.C3Fwd.ClassicalWaveLimit

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology

/-- Graph node P53G-CONV, constraint passage with first jets only
(P52-GAPS L268–270): both Raychaudhuri equations pass to a classical
limit using uniform convergence of the flux and its source along the
closed coordinate intervals. Second-jet convergence is unnecessary. -/
theorem p53gConv_constraints_of_first_limits
    {k : ℕ} {a b T Λ ε₀ : ℝ} (hab : a < b) (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Ω R P : ℝ → ℝ × ℝ → ℝ} {l r φ : ℝ × ℝ → ℝ}
    (hsol : ∀ ε ∈ Ioo 0 ε₀,
      IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) (Ω ε) (R ε) (P ε))
    (hl : ContDiffOn ℝ 2 l (Icc a b ×ˢ Icc 0 T))
    (hr : ContDiffOn ℝ 2 r (Icc a b ×ˢ Icc 0 T))
    (hφ : ContDiffOn ℝ 2 φ (Icc a b ×ˢ Icc 0 T))
    (hUL : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (fun p => Real.log (Ω ε p)) (Icc a b ×ˢ Icc 0 T))
      (iteratedFDerivWithin ℝ j l (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T))
    (hUR : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (R ε) (Icc a b ×ˢ Icc 0 T))
      (iteratedFDerivWithin ℝ j r (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T))
    (hUP : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (P ε) (Icc a b ×ˢ Icc 0 T))
      (iteratedFDerivWithin ℝ j φ (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T)) :
    let Q := Icc a b ×ˢ Icc 0 T
    ∀ p ∈ Q,
      partialU Q (fun q => (Real.exp (l q))⁻¹*partialU Q r q) p =
        -((Real.exp (l p))⁻¹*r p*partialU Q φ p^2) ∧
      partialV Q (fun q => (Real.exp (l q))⁻¹*partialV Q r q) p =
        -((Real.exp (l p))⁻¹*r p*partialV Q φ p^2) := by
  dsimp only
  let Q := Icc a b ×ˢ Icc 0 T
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hL := p53gConv_first_jet_limits hQ hUL
  have hR := p53gConv_first_jet_limits hQ hUR
  have hP := p53gConv_first_jet_limits hQ hUP
  let flux := fun (e : ℝ × ℝ) q => (Real.exp (l q))⁻¹*fderivWithin ℝ r Q q e
  let source := fun (e : ℝ × ℝ) q => -((Real.exp (l q))⁻¹*r q*(fderivWithin ℝ φ Q q e)^2)
  let fluxE := fun (e : ℝ × ℝ) ε q =>
    (Real.exp (Real.log (Ω ε q)))⁻¹*fderivWithin ℝ (R ε) Q q e
  let sourceE := fun (e : ℝ × ℝ) ε q =>
    -((Real.exp (Real.log (Ω ε q)))⁻¹*R ε q*(fderivWithin ℝ (P ε) Q q e)^2)
  have hcR (e : ℝ × ℝ) : ContDiffOn ℝ 1 (fun q => fderivWithin ℝ r Q q e) Q :=
    (hr.fderivWithin hQ (by norm_num)).clm_apply contDiffOn_const
  have hcP (e : ℝ × ℝ) : ContDiffOn ℝ 1 (fun q => fderivWithin ℝ φ Q q e) Q :=
    (hφ.fderivWithin hQ (by norm_num)).clm_apply contDiffOn_const
  have hcFlux (e : ℝ × ℝ) : ContDiffOn ℝ 1 (flux e) Q :=
    (((hl.of_le (by norm_num)).exp.inv (fun q hq => Real.exp_ne_zero _)).mul (hcR e))
  have hcSource (e : ℝ × ℝ) : ContinuousOn (source e) Q :=
    (((hl.exp.continuousOn.inv₀ (fun q hq => Real.exp_ne_zero _)).mul
      hr.continuousOn).mul ((hcP e).continuousOn.pow 2)).neg
  have hu (e : ℝ × ℝ) :
      TendstoUniformlyOn (fluxE e) (flux e) (𝓝[>] (0:ℝ)) Q ∧
      TendstoUniformlyOn (sourceE e) (source e) (𝓝[>] (0:ℝ)) Q := by
    have hj := p53gConv_uniform_prod hL.1
      (p53gConv_uniform_prod hR.1 (p53gConv_uniform_prod (hR.2 e) (hP.2 e)))
    have hjc := hl.continuousOn.prodMk
      (hr.continuousOn.prodMk ((hcR e).continuousOn.prodMk (hcP e).continuousOn))
    constructor
    · apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_Icc.prod isCompact_Icc)).mp
      exact p53gConv_continuous_composition
        (g := fun z : ℝ × ℝ × ℝ × ℝ => (Real.exp z.1)⁻¹*z.2.2.1)
        hj.tendstoLocallyUniformlyOn hjc (by intro q hq; fun_prop (disch := exact Real.exp_ne_zero _))
    · apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_Icc.prod isCompact_Icc)).mp
      exact p53gConv_continuous_composition
        (g := fun z : ℝ × ℝ × ℝ × ℝ => -((Real.exp z.1)⁻¹*z.2.1*z.2.2.2^2))
        hj.tendstoLocallyUniformlyOn hjc (by intro q hq; fun_prop (disch := exact Real.exp_ne_zero _))
  have hcE (e : ℝ × ℝ) (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) :
      ContDiffOn ℝ 1 (fluxE e ε) Q := by
    have hs := hsol ε hε
    have hlog : ContDiffOn ℝ 1 (fun q => Real.log (Ω ε q)) Q :=
      (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).of_le
        (by exact_mod_cast (show 1 ≤ k by have := hs.1; omega))
    have hrad : ContDiffOn ℝ 2 (R ε) Q := hs.2.2.2.1.of_le
      (by exact_mod_cast (show 2 ≤ k+1 by have := hs.1; omega))
    exact (hlog.exp.inv (fun q hq => Real.exp_ne_zero _)).mul
      ((hrad.fderivWithin hQ (by norm_num)).clm_apply contDiffOn_const)
  have hEq (e : ℝ × ℝ) (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) :
      EqOn (fluxE e ε) (fun q => (Ω ε q)⁻¹*fderivWithin ℝ (R ε) Q q e) Q := by
    intro q hq
    dsimp only [fluxE]
    rw [Real.exp_log ((hsol ε hε).2.2.2.2.2.1 q hq)]
  have hSourceEq (e : ℝ × ℝ) (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) (q : ℝ × ℝ) (hq : q ∈ Q) :
      sourceE e ε q = -((Ω ε q)⁻¹*R ε q*(fderivWithin ℝ (P ε) Q q e)^2) := by
    dsimp only [sourceE]
    rw [Real.exp_log ((hsol ε hε).2.2.2.2.2.1 q hq)]
  intro p hp
  constructor
  · have hd : ∀ ε ∈ Ioo 0 ε₀, ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun t => fluxE (1,0) ε (t,p.2))
          (sourceE (1,0) ε (s,p.2)) (Icc a b) s := by
      intro ε hε s hs
      have hp' : (s,p.2) ∈ Q := ⟨hs,hp.2⟩
      have hh := Calc.hasDerivWithinAt_slice_partialU (p := (s,p.2)) hp.2
        ((hcE (1,0) ε hε).differentiableOn one_ne_zero (s,p.2) hp')
      have he : partialU Q (fluxE (1,0) ε) (s,p.2) = sourceE (1,0) ε (s,p.2) := by
        rw [Calc.partialU_congr (hEq (1,0) ε hε) hp',hSourceEq (1,0) ε hε (s,p.2) hp']
        exact ((hsol ε hε).2.2.2.2.2.2 (s,p.2) hp').2.2.2.1
      rwa [he] at hh
    have hval := ((hu (1,0)).1.comp (fun t : ℝ => (t,p.2))).mono
      (show Icc a b ⊆ (fun t : ℝ => (t,p.2)) ⁻¹' Q from fun t ht => ⟨ht,hp.2⟩)
    have hder := ((hu (1,0)).2.comp (fun t : ℝ => (t,p.2))).mono
      (show Icc a b ⊆ (fun t : ℝ => (t,p.2)) ⁻¹' Q from fun t ht => ⟨ht,hp.2⟩)
    have hh := p53gConv_derivative_limit_on_interval hab hε₀ hd hval hder
      ((hcSource (1,0)).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht,hp.2⟩)) p.1 hp.1
    have hactual := Calc.hasDerivWithinAt_slice_partialU hp.2
      ((hcFlux (1,0)).differentiableOn one_ne_zero p hp)
    exact (hactual.derivWithin (uniqueDiffOn_Icc hab p.1 hp.1)).symm.trans
      (hh.derivWithin (uniqueDiffOn_Icc hab p.1 hp.1))
  · have hd : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun s => fluxE (0,1) ε (p.1,s))
          (sourceE (0,1) ε (p.1,t)) (Icc 0 T) t := by
      intro ε hε t ht
      have hp' : (p.1,t) ∈ Q := ⟨hp.1,ht⟩
      have hh := Calc.hasDerivWithinAt_slice_partialV (p := (p.1,t)) hp.1
        ((hcE (0,1) ε hε).differentiableOn one_ne_zero (p.1,t) hp')
      have he : partialV Q (fluxE (0,1) ε) (p.1,t) = sourceE (0,1) ε (p.1,t) := by
        rw [Calc.partialV_congr (hEq (0,1) ε hε) hp',hSourceEq (0,1) ε hε (p.1,t) hp']
        exact ((hsol ε hε).2.2.2.2.2.2 (p.1,t) hp').2.2.2.2
      rwa [he] at hh
    have hval := ((hu (0,1)).1.comp (fun t : ℝ => (p.1,t))).mono
      (show Icc 0 T ⊆ (fun t : ℝ => (p.1,t)) ⁻¹' Q from fun t ht => ⟨hp.1,ht⟩)
    have hder := ((hu (0,1)).2.comp (fun t : ℝ => (p.1,t))).mono
      (show Icc 0 T ⊆ (fun t : ℝ => (p.1,t)) ⁻¹' Q from fun t ht => ⟨hp.1,ht⟩)
    have hh := p53gConv_derivative_limit_on_interval hT hε₀ hd hval hder
      ((hcSource (0,1)).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hp.1,ht⟩)) p.2 hp.2
    have hactual := Calc.hasDerivWithinAt_slice_partialV hp.1
      ((hcFlux (0,1)).differentiableOn one_ne_zero p hp)
    exact (hactual.derivWithin (uniqueDiffOn_Icc hT p.2 hp.2)).symm.trans
      (hh.derivWithin (uniqueDiffOn_Icc hT p.2 hp.2))

end CriticalCollapse.C3Fwd
