module

public import CriticalCollapse.Proofs.ExtOwnerC.DcontExport
public import CriticalCollapse.Proofs.ExtOwnerC.Bootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph nodes P:main-proposition-exterior-region#difference-bootstrap
and #difference-pointwise-low (main-2026-12-04.tex L2256–2266):
instantiate the complete DCONT and bootstrap exports, then prove the
coefficient-one low estimate for the same actual family. Only the complete
PSI, DA1–DA4 and preliminary conclusions remain open. No bootstrap or
bottom-jet conclusion is assumed. -/
theorem differenceBootstrap_and_pointwiseLow_of_improvements (n k : ℕ) (Λ κ C_H C_ψ K₃ K₄ C_d C_PRE : ℝ)
    (a δ ε T χ δ₁ η₁ η₂ η₃ η₄ : ℝ)
    (hCψ : 0 ≤ C_ψ) (hδ₁ : 0 ≤ δ₁)
    (hδ : 0 < δ) (hδε : δ < ε) (hεin : ε < -a) (ha1 : |a| ≤ 1) (hT : 0 < T)
    (B : ExteriorBackground k n Λ κ C_H a) (F : ExteriorAuxiliaryFamily B T) :
    let w := Elem.b0c n^2+1
    let D := exteriorAux a ε T
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let R := fun p => F.radius δ p-F.radius ε p
    let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    let L := fun p => F.lapse δ p-F.lapse ε p
    let FF := Cm232.differenceForcing D (F.radius δ) (F.radius ε) (F.scalar ε)
    (hDifferencePreliminaryEstimates : ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] FF) (u,V)| ≤ C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    (hP53GPSI : ∀ σ : ℝ, 0 < σ → σ < -a →
      let E := exteriorAux a σ T
      let g := fun p => ((partialV E)^[k] (F.scalar σ)) p-((partialV B.domain)^[k] B.scalar) (p.1,0)
      (∀ p ∈ E, |g p| ≤ C_ψ*p.2*|p.1|^((k:ℝ)*w+δ₁)) ∧
      (∀ p ∈ E,
        (2/Real.sqrt (F.radius σ p))*derivWithin
          (fun u => Real.sqrt (F.radius σ (u,p.2))*g (u,p.2)) (Icc a (-σ)) p.1 =
        2*derivWithin (fun u => g (u,p.2)) (Icc a (-σ)) p.1+
          (partialU E (F.radius σ) p/F.radius σ p)*g p) ∧
      (∀ V ∈ Icc 0 T, g (-σ,V) = 0) ∧
      (∀ p ∈ E, |p.1|/4 ≤ F.radius σ p)) →
    (hP5IMPDA1 : C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁)) →
    (hP5IMPDA2 : C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂)) →
    (hP5IMPDA3 : (∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        incomingDifferenceEnergy D Φ a ε i u V ≤ K₃*ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)*(|u|^η₄+|u|^w)) ∧
      (C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃))) →
    (hP5IMPDA4 : (∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        outgoingDifferenceEnergy D Φ ε i u V ≤ K₄*ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) ∧
      (C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄))) →
    (C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] FF) (u,V)| ≤ C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) (u,V)| ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄)) := by
  dsimp only
  intro hPre hPSI hDA1 hDA2 hDA3 hDA4 hSM
  have hε : 0 < ε := hδ.trans hδε
  have ha : a < -ε := by linarith
  have hCont := p5impDcont_of_inputs n k Λ κ C_H C_ψ K₃ K₄ C_d
    a δ ε T χ δ₁ η₁ η₂ η₃ η₄ hCψ hδ₁ hδ hδε hεin ha1 hT B F
    hPSI hDA1 hDA2 hDA3 hDA4 hSM
  have hBoot := mainPropositionExteriorRegion_differenceBootstrap_of_inputs n k
    (Ωδ := F.lapse δ) (rδ := F.radius δ) (φδ := F.scalar δ)
    (Ωε := F.lapse ε) (rε := F.radius ε) (φε := F.scalar ε)
    hε hεin hT.le hPre hCont
  refine ⟨hBoot,?_⟩
  have hsub : exteriorAux a ε T ⊆ exteriorAux a δ T :=
    fun p hp => ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hsδ := F.solution δ hδ (hδε.trans hεin)
  have hsε := F.solution ε hε hεin
  have hz := exteriorAuxiliaryFamily_differenceJets B F hδ hδε hεin hT
  exact P51x289.mainPropositionExteriorRegion_differencePointwiseLow_of_inputs n k hε hT hsε.2.1
    ((hsδ.2.2.2.2.1.mono hsub).sub hsε.2.2.2.2.1)
    (fun u hu j hj => (hz u hu).1 j hj) hBoot

end CriticalCollapse.ExtOwnerC
