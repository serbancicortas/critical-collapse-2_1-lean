module

public import CriticalCollapse.Proofs.CovRootB.IntegratedRoot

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

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-ROOT (COVERING L.33–43, L.335–346): construct the
source cutoffs before the cone and family are chosen, then assemble all six
root clauses. The complete D6-CUTOFFS conclusion is proved internally
from the complete B0-RPOS conclusion. Every remaining analytic predecessor
retains its full source conclusion; epsilon is chosen after the radius. -/
theorem covRoot_atSourceCutoffs_of_inputs {eta Cd Cc epsMG : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (eps epsStar : ℝ → ℝ)
    (negativeDatum : ℝ → ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ → ℝ)
    (scalar : ℝ → ℝ → ℝ × ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (inverseF inversef : ℝ → ℝ → ℝ) (sourceCutoffs : ℝ → Set ℝ)
    (D0 : ℝ → ℝ → Set (ℝ × ℝ)) (O0 r0 psi0 : ℝ → ℝ → ℝ × ℝ → ℝ)
    (hB0_RPOS :
      (∀ p ∈ b0P n uIn V0, p.2 ≠ b0VGamma n p.1 → 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2)
    :
    let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let Vsharp := min (k1 * V0 / 2) V0
    let Vflat := Vsharp / 2
    ∀ (hBN_DEF : ∀ u ∈ Ioo uIn 0,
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
        HasTrappedCircle D rm ∧ HasSpacelikeOnlySingularity (r (u, Vflat)) D rm),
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
  dsimp only
  intro hBN_DEF hBN_REG hB0_MAIN hCOV_GAUGE hBN13 hBP_EXIST_lam
    hCOV_ROOT_trappedSpacelike
  let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
  let Vsharp := min (k1 * V0 / 2) V0
  let Vflat := Vsharp / 2
  have hc := covD6_cutoffs_of_inputs r hkappa hCE huIn hV0 hB0_RPOS
  have hd6 :
      k1 = min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ∧
      V0 = V0 ∧ Vsharp = min (k1 * V0 / 2) V0 ∧ Vsharp = k1 * V0 / 2 ∧
      Vflat = Vsharp / 2 ∧ Vflat ∈ Ioo 0 V0 ∧
      r (uIn, Vflat) = r (uIn, Vflat) ∧ 0 < r (uIn, Vflat) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, 0) = r (u, 0) ∧ 2 * r (u, 0) = 2 * r (u, 0) ∧
        r (u, Vflat) = r (u, Vflat) :=
    ⟨rfl, rfl, rfl, hc.2.2.1, rfl, hc.2.2.2.1, rfl,
      hc.2.2.2.2.2.1, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  exact covRoot_integratedSource_of_inputs hn hkappa hCE hsmall hB0IN51 hd6
    hΛ huIn eps epsStar negativeDatum phiZero scalar xi inverseF inversef sourceCutoffs
    D0 O0 r0 psi0 hB0_RPOS hBN_DEF hBN_REG hB0_MAIN hCOV_GAUGE hBN13
    hBP_EXIST_lam hCOV_ROOT_trappedSpacelike

end Background
end CriticalCollapse.CovRootB
