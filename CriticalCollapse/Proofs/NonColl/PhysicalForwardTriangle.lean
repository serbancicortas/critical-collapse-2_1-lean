module

public import CriticalCollapse.Proofs.B0Univ.WiringForwardRegularity
public import CriticalCollapse.Proofs.Fwd.Regularity
public import CriticalCollapse.Proofs.Mga268.Maximal

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 B0x287 Elem CextO

/-- Graph nodes BN-04 and C3-FWD (BRANCH-NEGATIVE L.147–153 and
C3-FUTURE-CENTRE L.466–467). On the supplied Section 3–5 background,
the full forward datum from Definition 6.1 has a classical development
on the closed triangle. The finite-cone mass gap and the classical
upgrade apply to the same area-radius datum and the same C² fields. -/
theorem bn12_forwardTriangle_on_background
    (n : ℕ) (hn : 4 ≤ n) (Λ kappa CE : ℝ) (hΛ : Λ < 0)
    (hkappa : 0 < kappa) (hCE : 0 < CE) :
    ∃ U > 0, ∃ Vstar > 0, ∀ {uIn V0 : ℝ}, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ {O r phi Ominus rminus phiminus : ℝ × ℝ → ℝ},
    ∀ (_hSol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r phi ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n O) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => phi (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) O r (u, b0VGamma n u) = 0 ∧
        phi (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (_hIn51 :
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
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))),
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      let R := forwardRadius r V0 ε
      let f := forwardDatum n r phi V0 ε
      uEps ε ∈ Ioo uIn 0 ∧
      ∃ ΩF rF φF : ℝ × ℝ → ℝ,
        IsDevelopment 3 Λ R f (domainOfDependence R) ΩF rF φF := by
  obtain ⟨UM,hUM,hMass⟩ :=
    B0Univ.mgApp_on_any_background n hn Λ kappa CE hΛ hkappa hCE
  obtain ⟨UF,Vstar,hUF,hVstar,hUpgrade⟩ :=
    B0Univ.c3Fwd_on_any_background_of_maximalC2 n hn Λ kappa CE hΛ hkappa hCE
  refine ⟨min UM UF,lt_min hUM hUF,Vstar,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hWidth O r phi Ominus rminus phiminus hSol hIn51
  obtain ⟨CG,hCG,ε₀,hε₀,hEpsilon,hForward⟩ :=
    hMass (hu.trans (min_le_left _ _)) huIn hV0 hSol hIn51
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε
  have ht := (hEpsilon.1.2 ε hε).1
  have htNeg := uEps_neg hε.1
  have htIn : uEps ε ∈ Ioo uIn 0 := by
    rw [abs_of_neg htNeg,abs_of_neg huIn] at ht
    exact ⟨neg_lt_neg_iff.mp ht,htNeg⟩
  obtain ⟨hR,hDatum,_,_,hEvery⟩ := hForward ε hε
  obtain ⟨D,ΩF,rF,φF,hMax,_⟩ := Mga268.gtMax2_exists_unique hΛ hR (Or.inl hDatum)
  have hD := hEvery D ΩF rF φF hMax
  subst D
  obtain ⟨hΩ,hr,hφ⟩ := hUpgrade (hu.trans (min_le_right _ _)) huIn hV0 hWidth
    hSol hIn51 ε hε.1 ⟨htIn.1.le,htIn.2⟩ ⟨⟨ΩF,rF,φF,hMax⟩,hEvery⟩
    _ ΩF rF φF hMax
  have hSolution := hMax.1.2.2.2.2.2.1
  refine ⟨htIn,ΩF,rF,φF,?_⟩
  exact c3Fwd_isDevelopment_three_of_solution hMax.1
    ⟨by norm_num,hSolution.2.1,hΩ,hr,hφ,hSolution.2.2.2.2.2.1,hSolution.2.2.2.2.2.2⟩

end CriticalCollapse.NonColl
