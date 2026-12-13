module

public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedRadiusCross
public import CriticalCollapse.Proofs.CondRR_F1_RI.PhysicalSources
public import CriticalCollapse.Proofs.CondRR_F1_RI.ConsumerRange

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData Ri211 RrChainA Rrx294 GarfExact

set_option autoImplicit false

/-- The signed lapse and radius estimates for I-1, I-2 and I-4, with a common
constant that can be enlarged to cover the matching curve as well. -/
theorem rrF1RI_pointwiseRows {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let U := rrF1RI_timeCutoff hn hΛ hη.1
    let e := rrF1RI_epsilonCutoff hn hΛ hη.1
    ∃ K > 0, ∀ C ≥ K,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
      let Ω := D.OmegaEpsSq
      let r := D.radiusEps
      let L := Rij276.logLapseError Ω ce
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let h₁ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h₂ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))^2)
      let h₃ := derivWithin h₂ (Icc a z)
      let active := fun (h : ℝ → ℝ) v => if a < v then h v else 0
      let V := partialV G
      let logΩ := fun p => Real.log (Ω p)
      -- I-1, I-2 and I-4, including the signed Region I lapse readings.
      ∀ p ∈ G,
        let u := |p.1|
        let v := |p.2|
        let X := u/v
        let q := X^(ce^2)
        let F := eps*|a|^(2-c^2*(c^2+1))
        let ℓ₁ := V logΩ p-active h₁ p.2
        let ℓ₂ := V (V logΩ) p-active h₂ p.2
        let B₁ := u^((1-ce^2)*(3+2*ce^2)/2)*Real.sqrt X
        let B₁' := r p*(u^(ce^2+1/2)*v^(-ce^2-1/2))
        let B₀ := r p*(u^(2*ce^2+1/2)*v^(-2*ce^2+1/2))
        |V L p-active h₁ p.2| ≤ C*B₁ ∧
        |V L p-active h₁ p.2| ≤ C*B₁' ∧
        |V (V L) p+Λ/2-active h₂ p.2| ≤ C*X^(ce^2+1) ∧
        |V (V (V L)) p-active h₃ p.2| ≤ C*u^(ce^2+1)*v^(-ce^2-2) ∧
        |lapse ce p*(Real.exp (L p-active H p.2)-1)| ≤ C*B₀ ∧
        F ≤ eps ∧ |active h₁ p.2| ≤ C*F*v⁻¹ ∧
        |active h₂ p.2| ≤ C*F*v^(-2 : ℝ) ∧
        |V Ω p-Ω p*ℓ₁| ≤ C*F*q*v⁻¹ ∧
        |V (V Ω) p-Ω p*(ℓ₂+ℓ₁^2)| ≤ C*F*q*v^(-2 : ℝ) ∧
        |V r p*active h₂ p.2+V (V r) p*active h₁ p.2| ≤ C*eps*u^(ce^2+2)*v^(-ce^2-2) ∧
        |partialU G (V (V r)) p| ≤ C*X^(ce^2+1) ∧
        |V (V r) p| ≤ C*r p*X^(ce^2+1) ∧
        |V (V (V r)) p| ≤ C*u^(ce^2+2)*v^(-ce^2-2) := by
  intro U e
  let M := (rrF1L1_source hn hΛ).choose
  have hM : 0 < M := (rrF1L1_source hn hΛ).choose_spec.1
  obtain ⟨P,hP,HP⟩ := rrF1RI_physicalLapseOnInheritedRange hn hΛ hη
  obtain ⟨K,hK,HK⟩ := rrF1RI_radiusCrossOnInheritedRange hn hΛ hη
  obtain ⟨R,hR,_,_,_,_,_,_,HR⟩ := rrF1RI_radiusDerivativesOnInheritedRange hn hΛ hη
  obtain ⟨T,hT,HT⟩ := rrF1RI_outgoingRadiusOnInheritedRange hn hΛ hη
  obtain ⟨hU₁,_,_,hUL,heL1,hNum⟩ := rrF1RI_cutoffBounds hn hΛ hη
  let bound := M+P+K+R+T
  have hBound : 0 < bound := by dsimp only [bound]; positivity
  refine ⟨bound,hBound,?_⟩
  intro C hC
  have hMC : M ≤ C := le_trans (show M ≤ bound by dsimp only [bound]; linarith only [hP,hK,hR,hT]) hC
  have hPC : P ≤ C := le_trans (show P ≤ bound by dsimp only [bound]; linarith only [hM,hK,hR,hT]) hC
  have hKC : K ≤ C := le_trans (show K ≤ bound by dsimp only [bound]; linarith only [hM,hP,hR,hT]) hC
  have hRC : R ≤ C := le_trans (show R ≤ bound by dsimp only [bound]; linarith only [hM,hP,hK,hT]) hC
  have hTC : T ≤ C := le_trans (show T ≤ bound by dsimp only [bound]; linarith only [hM,hP,hK,hR]) hC
  have grow {D x w : ℝ} (hD : D ≤ C) (hw : 0 ≤ w) (h : x ≤ D*w) : x ≤ C*w :=
    h.trans (mul_le_mul_of_nonneg_right hD hw)
  have grow₂ {D x w z : ℝ} (hD : D ≤ C) (hw : 0 ≤ w) (hz : 0 ≤ z) (h : x ≤ D*w*z) :
      x ≤ C*w*z := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hw) hz)
  have grow₃ {D x w z t : ℝ} (hD : D ≤ C) (hw : 0 ≤ w) (hz : 0 ≤ z) (ht : 0 ≤ t)
      (h : x ≤ D*w*z*t) : x ≤ C*w*z*t :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hw) hz) ht)
  intro c hc uIn hu eps he a z G ce D hDB hDG hdB hdG Ω r L H h₁ h₂ h₃ active V logΩ
  have hu₁ : -1 ≤ uIn := (neg_le_neg hU₁).trans hu.1
  have he' : eps < e := he.2.trans_le (min_le_left _ _)
  have hIn := rrF1RI_beforeEpsilonEnd hu₁ hu.2 he.1 (he.2.trans_le (min_le_right _ _))
  have huL : |uIn| ≤ (rrF1L1_source hn hΛ).choose_spec.2.choose := by
    rw [abs_of_neg hu.2]
    exact (neg_le_of_neg_le hu.1).trans hUL
  have heL : eps < (rrF1L1_source hn hΛ).choose_spec.2.choose_spec.2.choose :=
    he'.trans_le heL1
  have hRows := rrF1RI_signedLapseOnPrescribedFields hn hΛ c hc uIn hu.2
    huL eps he.1 heL hIn D hDB hDG hdB hdG
  intro p hp u v X q F ℓ₁ ℓ₂ B₁ B₁' B₀
  obtain ⟨h₁b,h₁b',h₂b,h₃b,h₀b,hA₁,hA₂⟩ := hRows.2 p hp
  obtain ⟨hP₁,hP₂⟩ := rrF1RI_applyOnRange hn hΛ hη HP c hc uIn hu eps he D hDB hDG hdB hdG p hp
  have hCross := rrF1RI_applyOnRange hn hΛ hη HK c hc uIn hu eps he D hDB hDG hdB hdG p hp
  have hMixed := (rrF1RI_applyOnRange hn hΛ hη HR c hc uIn hu eps he D hDB hDG hdB hdG p hp).1
  obtain ⟨hVV,hVVV⟩ := rrF1RI_applyOnRange hn hΛ hη HT c hc uIn hu eps he D hDB hDG hdB hdG p hp
  have hr : 0 ≤ r p := (hdG.1 p hp).1
  have hF : 0 ≤ F := mul_nonneg he.1.le (Real.rpow_nonneg (abs_nonneg _) _)
  have hq : 0 ≤ q := by dsimp only [q,X,u,v]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁,u,X,v]; positivity
  have hB₁' : 0 ≤ B₁' := by dsimp only [B₁',u,v]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀,u,v]; positivity
  have hX₁ : 0 ≤ X^(ce^2+1) := by dsimp only [X,u,v]; positivity
  have hu' : 0 ≤ u := abs_nonneg _
  have hv' : 0 ≤ v := abs_nonneg _
  refine ⟨grow hMC hB₁ h₁b,grow hMC hB₁' h₁b',grow hMC hX₁ h₂b,
    grow₂ hMC (by positivity) (by positivity) h₃b,grow hMC hB₀ h₀b,
    hNum c eps hc he.1 he'.le,grow₂ hMC hF (by positivity) hA₁,
    grow₂ hMC hF (by positivity) hA₂,grow₃ hPC hF hq (by positivity) hP₁,
    grow₃ hPC hF hq (by positivity) hP₂,grow₃ hKC he.1.le (by positivity) (by positivity) hCross,
    grow hRC hX₁ hMixed,grow₂ hTC hr hX₁ hVV,grow₂ hTC (by positivity) (by positivity) hVVV⟩

end CriticalCollapse.Cond
