module

public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceDuExport
public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceDvkExport
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyJets
public import CriticalCollapse.Proofs.P51x289.LowExport

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-du
(main-2026-12-04.tex L2267–2284): full conditional export for the
ACTUAL auxiliary family. Existence, positivity, source bottom jets and
outgoing Taylor data are supplied internally by the family and landed
characteristic transport. Only complete open predecessor conclusions
remain, with all coefficients chosen before the domains and family. -/
theorem mainPropositionExteriorRegion_differencePointwiseDu_of_family_inputs
    (n k : ℕ) (Λ κ C_H C_A C_PRE δ₁ δ₂ η₁ η₂ η₃ η₄ : ℝ)
    (hCH : 1 ≤ C_H) (hCA : 1 ≤ C_A) (hPRE : 0 ≤ C_PRE)
    (hη : η₄ ≤ Elem.b0c n^2+1+η₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ a σ ε T χ : ℝ,
    0 < σ → σ < ε → ε < -a → |a| ≤ 1 → 0 < T → T ≤ 1 →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let Φ := fun p => (F.scalar σ) p-(F.scalar ε) p
    let R := fun p => (F.radius σ) p-(F.radius ε) p
    let L := fun p => (F.lapse σ) p-(F.lapse ε) p
    let Λℓ := fun p => Real.log ((F.lapse σ) p)-Real.log ((F.lapse ε) p)
    let ψ := Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar σ)
    let ℓ := fun p => Real.log ((F.lapse σ) p)
    (hAuxiliaryExteriorRegion : let DA := Icc a (-σ) ×ˢ Icc 0 T
      IsDoubleNullSolution k Λ DA (F.lapse σ) (F.radius σ) (F.scalar σ) ∧
      (∀ p ∈ DA, 0 < (F.radius σ) p) ∧ ∀ p ∈ DA,
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i+1] (F.radius σ)) p-((partialV B.domain)^[i+1] B.radius) (p.1,0)| ≤
          p.2*|p.1|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV DA)^[i] ℓ) p-((partialV B.domain)^[i] (fun q => Real.log (B.lapse q))) (p.1,0)| ≤
          p.2*|p.1|^((i:ℝ)*w+δ₂) ∧
        incomingDifferenceEnergy DA ψ a σ i p.1 p.2 ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*w) ∧
        outgoingDifferenceEnergy DA ψ σ i p.1 p.2 ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*w)) ∧
      |partialV DA (F.radius σ) p-(κ/2)*|p.1|^(w+1)| ≤ C_A*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      |(F.radius σ) p+p.1/2| ≤ C_A*|p.1|^(w+1) ∧
      |p.1|/4 ≤ (F.radius σ) p ∧ (F.radius σ) p ≤ |p.1| ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i+1] (F.radius σ)) p| ≤ C_A*|p.1|^(((i:ℝ)+1)*w+1) ∧
        |((partialV DA)^[i] (F.radius σ)) p-((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w+1)) ∧
      (C_A⁻¹*|p.1|^(w-1) ≤ (F.lapse σ) p ∧ (F.lapse σ) p ≤ C_A*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j+1 ≤ k → |((partialV DA)^[j] ℓ) p| ≤ C_A*|p.1|^((j:ℝ)*w)) ∧
      |partialU DA (F.radius σ) p+1/2| ≤ C_A*|p.1|^w ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU DA ((partialV DA)^[i] (F.radius σ)) p-partialU B.domain ((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w)) ∧
      (∀ i : ℕ, i+1 ≤ k → |Cm232.renormalizedForcing (Icc a (-σ)) DA (F.radius σ) ψ i p| ≤
        C_A*p.2*|p.1|^(((i:ℝ)+1)*w+δ₁-1)) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i] (F.scalar σ)) p-((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤ C_A*p.2*|p.1|^(((i:ℝ)+1)*w)) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU DA ((partialV DA)^[i] (F.scalar σ)) p-partialU B.domain ((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w-1)) ∧
      (|2*Cm232.mixedV (Icc a (-σ)) DA k (F.scalar σ) p+partialU DA (F.radius σ) p/(F.radius σ) p*((partialV DA)^[k] (F.scalar σ)) p| ≤
        C_A*|p.1|^((k:ℝ)*w-1) ∧ |((partialV DA)^[k] (F.scalar σ)) p| ≤ C_A*|p.1|^((k:ℝ)*w)) ∧
      (|((partialV DA)^[k] ℓ) p| ≤ C_A*(|((partialV DA)^[k] ℓ) (-σ,p.2)|+
        ∫ s in p.1..(-σ), |((partialV DA)^[k-1] (F.lapse σ)) (s,p.2)|+
          ∑ j ∈ Finset.range k, |Cm232.mixedV (Icc a (-σ)) DA j (F.scalar σ) (s,p.2)*((partialV DA)^[k-j] (F.scalar σ)) (s,p.2)|) ∧
        |((partialV DA)^[k] ℓ) p| ≤ C_A*(σ^((k:ℝ)*w)+|p.1|^((k:ℝ)*w)) ∧
        C_A*(σ^((k:ℝ)*w)+|p.1|^((k:ℝ)*w)) ≤ (2*C_A)*|p.1|^((k:ℝ)*w) ∧
        |((partialV DA)^[k] ℓ) p| ≤ (2*C_A)*|p.1|^((k:ℝ)*w)) ∧
      |((partialV DA)^[k+1] (F.radius σ)) p| ≤ C_A*|p.1|^(((k:ℝ)+1)*w+1) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i+1] (F.radius σ)) p-((partialV B.domain)^[i+1] B.radius) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+2)*w+1) ∧
        |((partialV DA)^[i] ℓ) p-((partialV B.domain)^[i] (fun q => Real.log (B.lapse q))) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w) ∧
        incomingDifferenceEnergy DA ψ a σ i p.1 p.2 ≤ C_A*p.2^2*|p.1|^(2*((i:ℝ)+1)*w) ∧
        outgoingDifferenceEnergy DA ψ σ i p.1 p.2 ≤ C_A*p.2^2*|p.1|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing (Icc a (-σ)) DA (F.radius σ) ψ i p| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+2)*w-1))) →
    (hDifferenceBootstrap : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] (Cm232.differenceForcing D (F.radius σ) (F.radius ε) (F.scalar ε))) (u,V)| ≤
        C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |partialU D ((partialV D)^[i] Φ) (u,V)| ≤ C*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄-1) := by
  obtain ⟨C,hC,hbound⟩ := mainPropositionExteriorRegion_differencePointwiseDu_of_inputs
    n k Λ κ C_H C_A C_PRE δ₁ δ₂ η₁ η₂ η₃ η₄ hCH hCA hPRE hη
  refine ⟨C,hC,?_⟩
  intro a σ ε T χ hσ hσε hεin ha1 hT hT1 B F
  dsimp only
  intro hAux hBoot
  have hε : 0 < ε := hσ.trans hσε
  have ha : a < -ε := by linarith
  have hz := exteriorAuxiliaryFamily_differenceJets B F hσ hσε hεin hT
  exact hbound a σ ε T χ hσ hσε hε ha ha1 hT hT1 B
    (F.lapse σ) (F.radius σ) (F.scalar σ) (F.lapse ε) (F.radius ε) (F.scalar ε)
    (F.solution ε hε hεin) (F.radius_pos ε hε hεin)
    (fun u hu j hj => (hz u hu).1 j hj) hAux hBoot

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-dvk
(main-2026-12-04.tex L2267–2284): full conditional export for the
ACTUAL auxiliary family. Existence, positivity, source bottom jets and
outgoing Taylor data are supplied internally by the family and landed
characteristic transport. Only complete open predecessor conclusions
remain, with all coefficients chosen before the domains and family. -/
theorem mainPropositionExteriorRegion_differencePointwiseDvk_of_family_inputs
    (n k : ℕ) (Λ κ C_H C_A C_PRE C_low C_du C_DTOP δ₁ δ₂ η₁ η₂ η₃ η₄ : ℝ)
    (hCH : 1 ≤ C_H) (hCA : 1 ≤ C_A) (hPRE : 0 ≤ C_PRE)
    (hlow : 0 ≤ C_low) (hdu : 0 ≤ C_du) (hDTOP : 0 ≤ C_DTOP)
    (hη₁ : 0 ≤ η₁) (hη : η₁ ≤ η₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ a σ ε T χ : ℝ,
    0 < σ → σ < ε → ε < -a → |a| ≤ 1 → 0 < T → T ≤ 1 →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let Φ := fun p => (F.scalar σ) p-(F.scalar ε) p
    let R := fun p => (F.radius σ) p-(F.radius ε) p
    let L := fun p => (F.lapse σ) p-(F.lapse ε) p
    let Λℓ := fun p => Real.log ((F.lapse σ) p)-Real.log ((F.lapse ε) p)
    let ψ := Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar σ)
    let ℓ := fun p => Real.log ((F.lapse σ) p)
    (hAuxiliaryExteriorRegion : let DA := Icc a (-σ) ×ˢ Icc 0 T
      IsDoubleNullSolution k Λ DA (F.lapse σ) (F.radius σ) (F.scalar σ) ∧
      (∀ p ∈ DA, 0 < (F.radius σ) p) ∧ ∀ p ∈ DA,
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i+1] (F.radius σ)) p-((partialV B.domain)^[i+1] B.radius) (p.1,0)| ≤
          p.2*|p.1|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV DA)^[i] ℓ) p-((partialV B.domain)^[i] (fun q => Real.log (B.lapse q))) (p.1,0)| ≤
          p.2*|p.1|^((i:ℝ)*w+δ₂) ∧
        incomingDifferenceEnergy DA ψ a σ i p.1 p.2 ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*w) ∧
        outgoingDifferenceEnergy DA ψ σ i p.1 p.2 ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*w)) ∧
      |partialV DA (F.radius σ) p-(κ/2)*|p.1|^(w+1)| ≤ C_A*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      |(F.radius σ) p+p.1/2| ≤ C_A*|p.1|^(w+1) ∧
      |p.1|/4 ≤ (F.radius σ) p ∧ (F.radius σ) p ≤ |p.1| ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i+1] (F.radius σ)) p| ≤ C_A*|p.1|^(((i:ℝ)+1)*w+1) ∧
        |((partialV DA)^[i] (F.radius σ)) p-((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w+1)) ∧
      (C_A⁻¹*|p.1|^(w-1) ≤ (F.lapse σ) p ∧ (F.lapse σ) p ≤ C_A*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j+1 ≤ k → |((partialV DA)^[j] ℓ) p| ≤ C_A*|p.1|^((j:ℝ)*w)) ∧
      |partialU DA (F.radius σ) p+1/2| ≤ C_A*|p.1|^w ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU DA ((partialV DA)^[i] (F.radius σ)) p-partialU B.domain ((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w)) ∧
      (∀ i : ℕ, i+1 ≤ k → |Cm232.renormalizedForcing (Icc a (-σ)) DA (F.radius σ) ψ i p| ≤
        C_A*p.2*|p.1|^(((i:ℝ)+1)*w+δ₁-1)) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i] (F.scalar σ)) p-((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤ C_A*p.2*|p.1|^(((i:ℝ)+1)*w)) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU DA ((partialV DA)^[i] (F.scalar σ)) p-partialU B.domain ((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w-1)) ∧
      (|2*Cm232.mixedV (Icc a (-σ)) DA k (F.scalar σ) p+partialU DA (F.radius σ) p/(F.radius σ) p*((partialV DA)^[k] (F.scalar σ)) p| ≤
        C_A*|p.1|^((k:ℝ)*w-1) ∧ |((partialV DA)^[k] (F.scalar σ)) p| ≤ C_A*|p.1|^((k:ℝ)*w)) ∧
      (|((partialV DA)^[k] ℓ) p| ≤ C_A*(|((partialV DA)^[k] ℓ) (-σ,p.2)|+
        ∫ s in p.1..(-σ), |((partialV DA)^[k-1] (F.lapse σ)) (s,p.2)|+
          ∑ j ∈ Finset.range k, |Cm232.mixedV (Icc a (-σ)) DA j (F.scalar σ) (s,p.2)*((partialV DA)^[k-j] (F.scalar σ)) (s,p.2)|) ∧
        |((partialV DA)^[k] ℓ) p| ≤ C_A*(σ^((k:ℝ)*w)+|p.1|^((k:ℝ)*w)) ∧
        C_A*(σ^((k:ℝ)*w)+|p.1|^((k:ℝ)*w)) ≤ (2*C_A)*|p.1|^((k:ℝ)*w) ∧
        |((partialV DA)^[k] ℓ) p| ≤ (2*C_A)*|p.1|^((k:ℝ)*w)) ∧
      |((partialV DA)^[k+1] (F.radius σ)) p| ≤ C_A*|p.1|^(((k:ℝ)+1)*w+1) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i+1] (F.radius σ)) p-((partialV B.domain)^[i+1] B.radius) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+2)*w+1) ∧
        |((partialV DA)^[i] ℓ) p-((partialV B.domain)^[i] (fun q => Real.log (B.lapse q))) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w) ∧
        incomingDifferenceEnergy DA ψ a σ i p.1 p.2 ≤ C_A*p.2^2*|p.1|^(2*((i:ℝ)+1)*w) ∧
        outgoingDifferenceEnergy DA ψ σ i p.1 p.2 ≤ C_A*p.2^2*|p.1|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing (Icc a (-σ)) DA (F.radius σ) ψ i p| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+2)*w-1))) →
    (hDifferenceBootstrap : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] (Cm232.differenceForcing D (F.radius σ) (F.radius ε) (F.scalar ε))) (u,V)| ≤
        C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    (hDifferencePointwiseLow : ∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) p| ≤ C_low*ε^χ*p.2^(3/2:ℝ)*|p.1|^((i:ℝ)*w+η₄)) →
    (hDifferencePointwiseDu : ∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |partialU D ((partialV D)^[i] Φ) p| ≤ C_du*ε^χ*p.2^(3/2:ℝ)*|p.1|^((i:ℝ)*w+η₄-1)) →
    (hP53GDTOP : ∀ p ∈ D, |((partialV D)^[k] Φ) p| ≤ C_DTOP*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁)) →
    ∀ p ∈ D,
      |2*Cm232.mixedV (Icc a (-ε)) D k Φ p+
        partialU D (fun q => Real.log ((F.radius σ) q)) p*((partialV D)^[k] Φ) p| ≤
          C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1) ∧
      |((partialV D)^[k] Φ) p| ≤
        2*|((partialV (Icc a (-σ) ×ˢ Icc 0 T))^[k] (F.scalar σ)) (-ε,p.2)-
          ((partialV B.domain)^[k] B.scalar) (-ε,0)|+C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁) ∧
      |((partialV D)^[k] Φ) p| ≤ C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁) := by
  obtain ⟨C,hC,hbound⟩ := mainPropositionExteriorRegion_differencePointwiseDvk_of_inputs
    n k Λ κ C_H C_A C_PRE C_low C_du C_DTOP δ₁ δ₂ η₁ η₂ η₃ η₄
    hCH hCA hPRE hlow hdu hDTOP hη₁ hη
  refine ⟨C,hC,?_⟩
  intro a σ ε T χ hσ hσε hεin ha1 hT hT1 B F
  dsimp only
  intro hAux hBoot hLow hDu hTop
  have hε : 0 < ε := hσ.trans hσε
  have ha : a < -ε := by linarith
  have hTaylor : ∀ V ∈ Icc 0 T, F.scalar ε (-ε,V) =
      Ode.taylorPoly k (fun j => ((partialV B.domain)^[j] B.scalar) (-ε,0)) V := by
    intro V hV
    rw [F.outgoing_scalar ε hε hεin V hV]
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    ring
  exact hbound a σ ε T χ hσ hσε hε ha ha1 hT hT1 B
    (F.lapse σ) (F.radius σ) (F.scalar σ) (F.lapse ε) (F.radius ε) (F.scalar ε)
    (F.solution ε hε hεin) (F.radius_pos ε hε hεin) hTaylor hAux hBoot hLow hDu hTop

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-low
(main-2026-12-04.tex L2263–2266): the literal full eight-clause bootstrap
conclusion gives the coefficient-one low pointwise estimate for the actual
auxiliary family. Domain restriction, regularity and every zero bottom
jet are derived internally from the source family and landed transport. -/
theorem mainPropositionExteriorRegion_differencePointwiseLow_of_family_inputs
    (n k : ℕ) (Λ κ C_H C_PRE : ℝ) (a σ ε T χ η₁ η₂ η₃ η₄ : ℝ)
    (hσ : 0 < σ) (hσε : σ < ε) (hεin : ε < -a) (hT : 0 < T)
    (B : ExteriorBackground k n Λ κ C_H a) (F : ExteriorAuxiliaryFamily B T) :
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar σ p-F.scalar ε p
    let R := fun p => F.radius σ p-F.radius ε p
    let L := fun p => F.lapse σ p-F.lapse ε p
    let Λℓ := fun p => Real.log (F.lapse σ p)-Real.log (F.lapse ε p)
    (hDifferenceBootstrap : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] (Cm232.differenceForcing D (F.radius σ) (F.radius ε) (F.scalar ε))) (u,V)| ≤
        C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) (u,V)| ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄) := by
  dsimp only
  intro hBoot
  have hε : 0 < ε := hσ.trans hσε
  have hσin : σ < -a := hσε.trans hεin
  have hsub : exteriorAux a ε T ⊆ exteriorAux a σ T :=
    fun p hp => ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hsσ := F.solution σ hσ hσin
  have hsε := F.solution ε hε hεin
  have hz := exteriorAuxiliaryFamily_differenceJets B F hσ hσε hεin hT
  exact P51x289.mainPropositionExteriorRegion_differencePointwiseLow_of_inputs n k hε hT hsε.2.1
    ((hsσ.2.2.2.2.1.mono hsub).sub hsε.2.2.2.2.1)
    (fun u hu j hj => (hz u hu).1 j hj) hBoot

end CriticalCollapse.ExtOwnerC
