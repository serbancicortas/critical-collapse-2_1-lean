module

public import CriticalCollapse.Proofs.Prio10.PrescribedRR654SeamGeometry

@[expose] public section

namespace CriticalCollapse.Prio14

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- S2-C0 (BDFAM-CLOSE §2.1) on the prescribed standing background.
The uniform incoming-radius estimates extended by the radius equation
give the two radius comparisons, the radius-u and gamma-bar bounds
after tightening the cone cutoff. The G1 row and the complete RR-65-4
package use the same fields and closed derivative domain. -/
theorem s2C0_on_prescribed_background_of_curve_data (n : ℕ) (hn : 4 ≤ n) (Λ A : ℝ)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ CG ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let vE := epsilonVSeam n c Λ eps
      ∃ (D : NonCollapsingInteriorData t eps Λ) (E : NonCollapsingExteriorData D v vE V0),
      ∃ vStar ∈ Ioo v 0, ∃ O G R P : ℝ → ℝ,
        O t = 1 ∧
        (∀ z ∈ Icc (b0VGamma n t) V0, R z = rb (t,z) ∧ P z = (1-eps)*φb (t,z)) ∧
        (∀ z ∈ Ico (b0VGamma n t) 0, G z =
          2*(n : ℝ)*|z|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n z)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X := H V0
        let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
        let XL := fun x => (R (F x),Real.log (derivWithin F (Icc t X) x*G (F x)),P (F x))
        let a := fun u => -((1-eps)*c)*Real.log (-u)
        ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
          (fun p => Real.exp (mixedDatum t a XL p).2.1)
          (fun p => (mixedDatum t a XL p).1)
          (fun p => (mixedDatum t a XL p).2.2),
        let K := fun p : ℝ × ℝ => (p.1,H p.2)
        let S := strip2 uIn t vE
        IsMaximalBackwardDevelopment d ∧
        H vE = v ∧
        firstStrip c Λ uIn eps ⊆ d.domain ∧
        IsDoubleNullSolution 3 Λ (firstStrip c Λ uIn eps) d.lapse d.radius d.scalar ∧
        S ⊆ K ⁻¹' d.domain ∧ S ⊆ E.domainEps ∧
        (∀ p ∈ S,
          E.OmegaEpsSq p = d.lapse (K p)*derivWithin H (Icc vE 0) p.2 ∧
          E.radiusEps p = d.radius (K p) ∧ E.phiEps p = d.scalar (K p)) ∧
        D.domain = b0D uIn ∧ D.OmegaSq = paperLapse n Ωb ∧
        D.radius = (fun p => rb (toUV n p)) ∧ D.phi = (fun p => φb (toUV n p)) ∧
        E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
        let a0 := c^2
        let m := (n : ℝ)
        let T := |uEps eps|
        let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
        let w := tildeV eps a0 T γ
        let wE := w vE
        let fi := Function.invFunOn w (Icc vE 0)
        let Dw := strip2 uIn (uEps eps) wE
        let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
          Real.exp (-coneLogJacobian E a0 (fi p.2))
        let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
        let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
        let Lw := fun p => Real.log (Ωw p)
        (∀ p ∈ Dw,
          (4:ℝ)⁻¹ * |p.1| ≤ rw p ∧ rw p ≤ 4 * |p.1| ∧
          |partialU Dw rw p| ≤ 1 ∧ |bondiGammabar Dw rw p| ≤ 2 ∧
          |partialV Dw φw p| ≤ CG * (|p.1|^(a0+1)+|p.2|^(m-1)*|p.1|^(-(1:ℝ)/2))) ∧
        IsDoubleNullSolution 3 Λ (Dw ∩ {p | p.2 < 0}) Ωw rw φw ∧
        IsDoubleNullSolution 2 Λ Dw Ωw rw φw ∧
        ContDiffOn ℝ 3 φw (Dw) ∧
          ContDiffOn ℝ 3 Lw (Dw) ∧
          ContDiffOn ℝ 4 rw (Dw) ∧
          (∀ p ∈ Dw, |partialU Dw φw p| ≤ CG*|p.1|^(-1:ℝ)) ∧
          ∀ p ∈ Dw,
            CG⁻¹*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ≤ partialV (Dw) rw p ∧
            partialV (Dw) rw p ≤ CG*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ∧
            CG⁻¹*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ≤ (Ωw p / (partialV (Dw) rw p)) ∧
            (Ωw p / (partialV (Dw) rw p)) ≤ CG*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ∧
            CG⁻¹*|p.1|^a0 ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^a0 ∧
            |partialV (Dw) φw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
            |partialV (Dw) Lw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1-m/(a0+2))) ∧
            |partialV (Dw) (partialV (Dw) rw) p| ≤ CG*(|p.1|^(2*a0+3)+|p.1|^(a0+2)*|p.2|^(m-1-m/(a0+2))+|p.2|^(2*m-2)) ∧
            |partialV (Dw) (partialV (Dw) φw) p| ≤ CG*(|p.1|^(2*a0+2)+|fi p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
            |partialV (Dw) (partialV (Dw) Lw) p| ≤ CG*(|p.1|^(2*a0+2)+|fi p.2|^(m-2-m/(a0+2))) ∧
            |partialV (Dw) (partialV (Dw) (partialV (Dw) rw)) p| ≤ CG*(|p.1|^(3*a0+4)+|p.1|^(a0+2)*|fi p.2|^(m-2-m/(a0+2))+|fi p.2|^(2*m-3)) ∧
            |partialV (Dw) (partialV (Dw) (partialV (Dw) φw)) p| ≤ CG*(|p.1|^(3*a0+3)+|fi p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|fi p.2|^(m-2-m/(a0+2))*|p.1|^(a0+1)) := by
  obtain ⟨U0,hU0,hU01,e,he,he16,CG,hCG,CZ,hCZ,run⟩ :=
    Prio10.rr654_prescribed_with_seam_geometry n hn Λ A hΛ hA
  let U := min U0 (1/(4*CZ))
  have hCZ' : 0 < CZ := one_pos.trans_le hCZ
  refine ⟨U,lt_min hU0 (by positivity),(min_le_left _ _).trans hU01,e,he,he16,CG,hCG,?_⟩
  intro uIn hu V0 hV0 κ Ωb rb φb hBG hExt hCentre hData eps heps c t v vE
  have hu0 : uIn ∈ Ioo (-U0) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  obtain ⟨D,E,vStar,hvStar,O,G,R,P,hO,hTrace,hG, d,hMax,hSeam,hFirst,hFirstSol,
    hSecond,hSecondE,hFields,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,
    hNear,hOpenSol,hSol,hPhi,hLog,hR,hS1,hRows⟩ :=
    run uIn hu0 V0 hV0 κ Ωb rb φb hBG hExt hCentre hData eps heps
  refine ⟨D,E,vStar,hvStar,O,G,R,P,hO,hTrace,hG,d,hMax,hSeam,hFirst,hFirstSol,
    hSecond,hSecondE,hFields,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,
    ?_,hOpenSol,hSol,hPhi,hLog,hR,hS1,hRows⟩
  intro p hp
  have hT : t < 0 := uEps_neg heps.1
  have hp0 : p.1 < 0 := hp.2.1.trans_lt hT
  have hAbs : |p.1| ≤ U := by rw [abs_of_neg hp0]; linarith only [hp.1,hu.1]
  have hAbs1 := hAbs.trans ((min_le_left _ _).trans hU01)
  have hPow : |p.1|^(c^2+1) ≤ |p.1| := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (abs_pos.mpr hp0.ne) hAbs1 (show (1:ℝ) ≤ c^2+1 by linarith only [sq_nonneg c])
  have hSmall : CZ * |p.1|^(c^2+1) ≤ 1/4 := by
    calc
      _ ≤ CZ * (1/(4*CZ)) := mul_le_mul_of_nonneg_left
        (hPow.trans (hAbs.trans (min_le_right _ _))) hCZ'.le
      _ = _ := by field_simp
  have hRadiusSmall : CZ * |p.1|^(c^2+2) ≤ |p.1|/4 := by
    rw [show c^2+2 = (c^2+1)+1 by ring, Real.rpow_add (abs_pos.mpr hp0.ne),
      Real.rpow_one, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hSmall (abs_nonneg _)).trans_eq (by ring)
  obtain ⟨hRadiusErr,hRuErr⟩ := hNear p hp
  have hr := abs_le.mp (hRadiusErr.trans hRadiusSmall)
  have hru := abs_le.mp (hRuErr.trans hSmall)
  have hRu : |partialU _ _ p| ≤ (1:ℝ) := abs_le.mpr
    ⟨by linarith only [hru.1],by linarith only [hru.2]⟩
  refine ⟨by linarith only [hr.1], by linarith only [hr.2, abs_nonneg p.1],
    hRu, ?_, (hRows p hp).2.2.2.2.2.2.1⟩
  simpa only [bondiGammabar, abs_mul, abs_neg, mul_one, abs_of_pos (by norm_num : (0:ℝ) < 2)] using
    (mul_le_mul_of_nonneg_left hRu (by norm_num : (0:ℝ) ≤ 2))

end CriticalCollapse.Prio14
