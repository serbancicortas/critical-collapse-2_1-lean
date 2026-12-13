module

public import CriticalCollapse.Proofs.CovRootB.SourceCutoffs
public import CriticalCollapse.Proofs.CovRootB.CoveringSlice
public import CriticalCollapse.Proofs.CovRootB.AuditRoot
public import CriticalCollapse.Proofs.CovRootB.AuditEpsilon
public import CriticalCollapse.Proofs.CovRootB.AuditRegularity
public import CriticalCollapse.Proofs.CovRootB.AuditBranches
public import CriticalCollapse.Proofs.CovRootB.AuditGeometry

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Filter Topology B0 Elem

section Background
variable {n : ℕ} (hn : 4 ≤ n) {Λ kappa CE uIn V0 : ℝ}
    {O r phi Ominus rminus phiminus : ℝ × ℝ → ℝ}
    (hkappa : 0 < kappa) (hCE : 0 < CE)
    (hsmall : |uIn| ≤ min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O Ominus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn phi phiminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))

variable {k1 V6 Vsharp Vflat radius0 : ℝ} {rhoStar vStar radialSlice : ℝ → ℝ}
    (hD6_CUTOFFS :
      k1 = min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ∧
      V6 = V0 ∧ Vsharp = min (k1 * V0 / 2) V6 ∧ Vsharp = k1 * V0 / 2 ∧
      Vflat = Vsharp / 2 ∧ Vflat ∈ Ioo 0 V0 ∧
      radius0 = r (uIn, Vflat) ∧ 0 < radius0 ∧
      ∀ u ∈ Ico uIn 0,
        rhoStar u = r (u, 0) ∧ vStar u = 2 * rhoStar u ∧
        radialSlice u = r (u, Vflat))

include hn hkappa hCE hsmall hB0IN51 hD6_CUTOFFS in
/-- Graph node COV-ROOT (COVERING L.335–346): assemble the established results
on one restricted background and the actual BN/BP family.
Each remaining named predecessor has its complete source conclusion.
Covering, positive cutoff, family regularity, maximal existence, local
nakedness, non-collapse and centre profile are derived internally.
The fixed eta and background precede the radius; epsilon follows it.
The entire D6-CUTOFFS conclusion fixes the common widths and radii;
background smallness is its standing source choice. -/
theorem covRoot_integratedSource_of_inputs {eta Cd Cc epsMG : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0)
    (eps epsStar : ℝ → ℝ)
    (negativeDatum : ℝ → ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ → ℝ)
    (scalar : ℝ → ℝ → ℝ × ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (inverseF inversef : ℝ → ℝ → ℝ) (sourceCutoffs : ℝ → Set ℝ)
    (D0 : ℝ → ℝ → Set (ℝ × ℝ)) (O0 r0 psi0 : ℝ → ℝ → ℝ × ℝ → ℝ)
    (hB0_RPOS :
      (∀ p ∈ b0P n uIn V0, p.2 ≠ b0VGamma n p.1 → 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2)
    (hBN_DEF : ∀ u ∈ Ioo uIn 0,
      eps u = epsilon (Elem.eps1 u)
        (kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
        (kappa * Vflat * |u| ^ eta / (8 * Cc)) (epsStar u) epsMG
        (1 / Real.logb 2 (1 / R1fu287.r1fU_UF Λ hΛ (b0c n)
          (by have h := (b0Par_c_sq_mem n hn).1.1; linarith)
          (b0Par_c_sq_mem n hn).1.2)) ∧ 0 < eps u ∧
      (∀ lam ∈ Ioo (-eps u) 0, ∀ rho ∈ Icc 0 (r (u, Vflat)),
        negativeDatum u (-lam) rho = scalar u (-lam) (u, xi u (-lam) rho)) ∧
      (∀ rho ∈ Icc 0 (r (u, Vflat)), phiZero u rho = phi (u, inverseF u (2 * rho))) ∧
      ∀ cutoff ∈ sourceCutoffs u, eps u ≤ cutoff)
    (hBN_REG : ∀ u ∈ Ioo uIn 0,
      (∀ lam ∈ Ioc (-eps u) 0,
        ContDiffOn ℝ 3 (family (negativeDatum u) (phiZero u) (r (u, 0)) lam) (Icc 0 (r (u, Vflat)))) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-eps u) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 (r (u, Vflat)),
        |iteratedDerivWithin k (family (negativeDatum u) (phiZero u) (r (u, 0)) lam)
          (Icc 0 (r (u, Vflat))) x| ≤ M) ∧
      (∀ lam₀ ∈ Ioo (-eps u) 0, ∀ k ≤ 2,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (family (negativeDatum u) (phiZero u) (r (u, 0)) lam)
            (Icc 0 (r (u, Vflat))))
          (iteratedDerivWithin k (family (negativeDatum u) (phiZero u) (r (u, 0)) lam₀) (Icc 0 (r (u, Vflat))))
          (𝓝[Ioc (-eps u) 0] lam₀) (Icc 0 (r (u, Vflat)))) ∧
      (∀ k ≤ 2,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (family (negativeDatum u) (phiZero u) (r (u, 0)) lam)
            (Icc 0 (r (u, Vflat))))
          (iteratedDerivWithin k (family (negativeDatum u) (phiZero u) (r (u, 0)) 0) (Icc 0 (r (u, Vflat))))
          (𝓝[Ioc (-eps u) 0] 0) (Icc 0 (r (u, Vflat)))))
    (hB0_MAIN : ∀ u ∈ Ioo uIn 0, ∀ W ∈ Ioc 0 V0,
      0 < r (u, W) ∧ ContDiffOn ℝ 3 (phiZero u) (Icc 0 (r (u, W))) ∧
      D0 u W = domainOfDependence (r (u, W)) ∩ {p | p.1 < 2 * r (u, 0)} ∧
      IsMaximalDevelopment 3 Λ (r (u, W)) (phiZero u) (D0 u W) (O0 u W) (r0 u W) (psi0 u W) ∧
      (∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, W)) (phiZero u) D' O' r' psi' →
          D' = D0 u W ∧ EqOn O' (O0 u W) (D0 u W) ∧ EqOn r' (r0 u W) (D0 u W) ∧
          EqOn psi' (psi0 u W) (D0 u W)) ∧
      D0 u W ≠ domainOfDependence (r (u, W)) ∧
      (∀ p ∈ D0 u W, 0 < partialV (D0 u W) (r0 u W) p) ∧
      Geom.IsFirstSingularPoint (r (u, W)) (D0 u W) (2 * r (u, 0), 2 * r (u, 0)) ∧
      closure (D0 u W) \ D0 u W = {(2 * r (u, 0), 2 * r (u, 0))} ∪
        ({2 * r (u, 0)} ×ˢ Ioc (2 * r (u, 0)) (2 * r (u, W))) ∧
      singularBoundary (r (u, W)) (D0 u W) = ∅ ∧
      (centralSingularBoundary (D0 u W)).Nonempty ∧
      (2 * r (u, 0), 2 * r (u, 0)) ≠ (2 * r (u, W), 2 * r (u, W)) ∧
      ContDiffOn ℝ 3 (O0 u W) (D0 u W) ∧ ContDiffOn ℝ 4 (r0 u W) (D0 u W) ∧
      ContDiffOn ℝ 3 (psi0 u W) (D0 u W))

    (hCOV_GAUGE : ∀ u ∈ Ioo uIn 0,
      let F := fun V => 2 * r (u, V)
      let f := fun t => F (b0VGamma n t)
      let Psi := fun p : ℝ × ℝ => (f p.1, F p.2)
      let Pin := b0P n u Vflat
      let I := Icc (b0VGamma n u) Vflat
      DoubleNull.IsIncrDiffeoOn 4 F (inverseF u) I (Icc 0 (2 * r (u, Vflat))) ∧
      DoubleNull.IsIncrDiffeoOn 4 f (inversef u) (Ico u 0) (Ico 0 (2 * r (u, 0))) ∧
      ContDiffOn ℝ ⊤ f (Ico u 0) ∧ ContDiffOn ℝ ⊤ (inversef u) (Ico 0 (2 * r (u, 0))) ∧
      (∀ t ∈ Ico u 0, 1 ≤ derivWithin f (Ico u 0) t) ∧
      derivWithin f (Ico u 0) u = 1 ∧
      D0 u Vflat = domainOfDependence (r (u, Vflat)) ∩ {p | p.1 < 2 * r (u, 0)} ∧
      Psi '' Pin = D0 u Vflat ∧
      Psi '' ({u} ×ˢ I) = initialCone (r (u, Vflat)) ∧
      (∀ v ∈ Icc 0 (2 * r (u, Vflat)), r0 u Vflat (0, v) = v / 2) ∧
      Psi '' (Pin ∩ {p | p.2 = b0VGamma n p.1}) = D0 u Vflat ∩ centerLine ∧
      Psi (0, 0) = (2 * r (u, 0), 2 * r (u, 0)) ∧
      Psi '' (Pin ∩ {p | p.2 = 0}) = D0 u Vflat ∩ {p | p.2 = 2 * r (u, 0)} ∧
      Psi '' ({0} ×ˢ Icc 0 Vflat) = {2 * r (u, 0)} ×ˢ Icc (2 * r (u, 0)) (2 * r (u, Vflat)) ∧
      (∀ p ∈ D0 u Vflat,
        O0 u Vflat p = O ((inversef u) p.1, (inverseF u) p.2) /
          (derivWithin f (Ico u 0) ((inversef u) p.1) *
            derivWithin F I ((inverseF u) p.2)) ∧
        r0 u Vflat p = r ((inversef u) p.1, (inverseF u) p.2) ∧
        psi0 u Vflat p = phi ((inversef u) p.1, (inverseF u) p.2)) ∧
      ContDiffOn ℝ 3 (O0 u Vflat) (D0 u Vflat) ∧ ContDiffOn ℝ 4 (r0 u Vflat) (D0 u Vflat) ∧
      ContDiffOn ℝ 3 (psi0 u Vflat) (D0 u Vflat) ∧
      ∀ t ∈ Ico u 0,
        (∫ σ in f t..(2 * r (u, 0)), Real.sqrt (O0 u Vflat (σ, σ))) = |t| ∧
        psi0 u Vflat (f t, f t) = -Real.sqrt ((2 * n - 1) / (2 * n)) * Real.log (-t) ∧
        psi0 u Vflat (f t, f t) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in f t..(2 * r (u, 0)), Real.sqrt (O0 u Vflat (σ, σ))))
    (hBN13 : ∀ u ∈ Ioo uIn 0, ∀ lam ∈ Ioo (-eps u) 0,
      (∃ (D : Set (ℝ × ℝ)) (Om rm psim : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, Vflat))
          (family (negativeDatum u) (phiZero u) (r (u, 0)) lam) D Om rm psim) ∧
      ∀ (D : Set (ℝ × ℝ)) (Om rm psim : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, Vflat))
          (family (negativeDatum u) (phiZero u) (r (u, 0)) lam) D Om rm psim →
        D = domainOfDependence (r (u, Vflat)))
    (hBP_EXIST_lam : ∀ u ∈ Ioo uIn 0, ∀ lam : ℝ,
      (∃ (D : Set (ℝ × ℝ)) (Om rm psim : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ (r (u, Vflat)) (BpTheta2.family (phiZero u) (r (u, 0)) lam) D Om rm psim) ∧
      ∃ (D : Set (ℝ × ℝ)) (Om rm psim : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, Vflat)) (BpTheta2.family (phiZero u) (r (u, 0)) lam) D Om rm psim ∧
        ∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ (r (u, Vflat)) (BpTheta2.family (phiZero u) (r (u, 0)) lam) D' O' r' psi' →
          D' = D ∧ EqOn O' Om D ∧ EqOn r' rm D ∧ EqOn psi' psim D)
    (hCOV_ROOT_trappedSpacelike : ∀ u ∈ Ioo uIn 0, ∀ lam ∈ Ioo 0 (eps u),
      ∀ (D : Set (ℝ × ℝ)) (Om rm psim : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, Vflat))
          (family (negativeDatum u) (phiZero u) (r (u, 0)) lam) D Om rm psim →
        HasTrappedCircle D rm ∧ HasSpacelikeOnlySingularity (r (u, Vflat)) D rm) :
    ∃ r₀ > 0, ∀ rIn ∈ Ioo 0 r₀, ∃ ε > 0, ∃ φ : ℝ → ℝ → ℝ,
      DataFamilyRegularity ε rIn φ ∧
      (∀ lam ∈ Ioo (-ε) ε, ∃ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ → IsLocallyNaked rIn D r) ∧
      (∀ lam ∈ Ioo (-ε) 0, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ → ¬ FormsSingularity rIn D) ∧
      (∀ lam ∈ Ioo 0 ε, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ →
            HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ →
            ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
              ψ (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
                Real.log (∫ σ in s..b.1, Real.sqrt (Ω2 (σ, σ)))) := by
  obtain ⟨_, _, _, _, _, hflatBounds, _, _, _⟩ := hD6_CUTOFFS
  have hflat : 0 < Vflat := hflatBounds.1
  have hwidth : Vflat ≤ V0 := hflatBounds.2.le
  have hcover := covRoot_coveringFromBackground_of_inputs hB0IN51 huIn
    (show Vflat ∈ Icc 0 V0 from ⟨hflat.le, hwidth⟩)
    (fun p hp => ⟨(hB0_RPOS.2 p hp).2.1, (hB0_RPOS.2 p hp).1⟩)
  have hcut : ∀ u ∈ Ioo uIn 0,
      0 < r (u, 0) ∧ r (u, 0) < r (u, Vflat) := by
    intro u hu
    have hrestricted :
        (∀ p ∈ b0P n u V0, p.2 ≠ b0VGamma n p.1 → 0 < r p) ∧
        ∀ p ∈ regionExt u V0,
          r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2 := by
      constructor
      · intro p hp hne
        exact hB0_RPOS.1 p ⟨hu.1.le.trans hp.1, hp.2⟩ hne
      · intro p hp
        exact hB0_RPOS.2 p ⟨hu.1.le.trans hp.1, hp.2⟩
    have hc := covCutplus_fullSource_of_inputs hn hkappa hCE hsmall hB0IN51
      (phiZero := phiZero u) ⟨hu.1.le, hu.2⟩ hflat hwidth hrestricted
    exact ⟨hc.1.1.trans_le hc.1.2.1, hc.1.2.2.1⟩
  have hzero : ∀ u : ℝ, family (negativeDatum u) (phiZero u) (r (u, 0)) 0 = phiZero u := by
    intro u
    funext rho
    simp only [family, lt_self_iff_false, ite_false, BpTheta2.family, zero_mul, add_zero]
  apply covRoot_fullSource_of_inputs Λ hΛ n hn uIn
    (fun u => r (u, Vflat)) eps
    (fun u => family (negativeDatum u) (phiZero u) (r (u, 0)))
    hcover.1 hcover.2 (fun u => r (u, 0)) scalar phi xi inverseF
  · intro u hu
    obtain ⟨_, he, hn, hz, _⟩ := hBN_DEF u hu
    refine ⟨he, ?_, ?_, ?_⟩
    · intro lam hlam rho hrho
      simpa only [family, ite_eq_left hlam.2] using hn lam hlam rho hrho
    · intro rho hrho
      simpa only [hzero] using hz rho hrho
    · intro lam hlam rho _
      have hb : family (negativeDatum u) (phiZero u) (r (u, 0)) lam =
          BpTheta2.family (phiZero u) (r (u, 0)) lam := by
        funext x
        exact ite_eq_right (not_lt.mpr hlam)
      rw [hb, hzero]
  · intro u hu
    exact covRoot_familyRegularity_fullSource_of_inputs (negativeDatum u) (phiZero u)
      (hBN_DEF u hu).2.1 (hcut u hu).1 (hcut u hu).2 (hBN_REG u hu)
  · intro u hu
    exact covRoot_existMaximal_fullSource_of_inputs (negativeDatum u) (phiZero u)
      (hBN13 u hu) (hBP_EXIST_lam u hu)
  · intro u hu
    rw [hzero]
    exact covRoot_locallyNaked_fullSource_of_inputs (fun W => r (u, W)) (phiZero u)
      (D0 u) (O0 u) (r0 u) (psi0 u) (hB0_MAIN u hu) ⟨hflat, hwidth⟩
  · intro u hu
    exact covRoot_nonCollapse_fullSource_of_inputs (hBN13 u hu)
  · exact hCOV_ROOT_trappedSpacelike
  · intro u hu
    rw [hzero]
    exact covRoot_centreProfile_fullSource_of_inputs (fun W => r (u, W)) (phiZero u)
      (D0 u) (O0 u) (r0 u) (psi0 u) (hB0_MAIN u hu) ⟨hflat, hwidth⟩
      (inverseF u) (inversef u) O r phi (hCOV_GAUGE u hu)

end Background
end CriticalCollapse.CovRootB
