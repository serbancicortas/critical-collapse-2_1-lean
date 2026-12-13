module

public import CriticalCollapse.Proofs.RrChainD.ThirdAll
public import CriticalCollapse.Proofs.RrChainD.GScalarEdgeWeights
public import CriticalCollapse.Proofs.RrChainD.GZeroOrderQuotient

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull

/-- Analytic closure supporting STRIP2-G (STRIP2-CLOSE sections 4.1--4.6):
from an actual closed-strip C3 solution, zeroth-order coefficient bounds
and the permitted raw edge jets, derive REG and every G0--G4/lapse/S1
row in their source order with one coefficient fixed before the fields
and both cone scales. In particular no higher numerical interior row or
square-root edge bound is assumed. This theorem does not assert the
missing source construction or realization of its edge data, and its
analytic inputs are not named as full graph predecessors. -/
theorem strip2G_uniformAnalyticClosure {Λ a m K C : ℝ}
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) (hK : 1 ≤ K) (hC : 1 ≤ C) :
    ∃ R > 0, R ≤ 1 ∧ ∃ H ≥ (1 : ℝ),
    ∀ {uIn uEnd wEnd : ℝ} {Ω r φ : ℝ × ℝ → ℝ},
      uIn < uEnd → uEnd < 0 → wEnd < 0 → |uIn| ≤ R → |wEnd| ≤ 1 →
      IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ →
      |wEnd| ≤ K*|uEnd|^((a+2)/(2*m)) →
      |wEnd|^(m/(a+2)) ≤ K*|uEnd|^((1 : ℝ)/2) →
      (∀ p ∈ strip2 uIn uEnd wEnd, |p.1| ≤ C*r p) →
      (∀ p ∈ strip2 uIn uEnd wEnd, r p ≤ C*|p.1|) →
      (∀ p ∈ strip2 uIn uEnd wEnd, |partialU (strip2 uIn uEnd wEnd) r p| ≤ C) →
      (∀ p ∈ strip2 uIn uEnd wEnd, C⁻¹*(|p.1|^(a+2)+|p.2|^(2*m-1)) ≤ partialV (strip2 uIn uEnd wEnd) r p) →
      (∀ p ∈ strip2 uIn uEnd wEnd, partialV (strip2 uIn uEnd wEnd) r p ≤ C*(|p.1|^(a+2)+|p.2|^(2*m-1))) →
      (∀ p ∈ strip2 uIn uEnd wEnd, C⁻¹*|p.1|^a ≤ Ω p) →
      (∀ p ∈ strip2 uIn uEnd wEnd, Ω p ≤ C*|p.1|^a) →
      (∀ w ∈ Icc wEnd 0, |partialV (strip2 uIn uEnd wEnd) φ (uEnd,w)| ≤ C*(|uEnd|^(a+1)+|w|^(m-1)*|uEnd|^(-(1 : ℝ)/2))) →
      (∀ w ∈ Icc wEnd 0, |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) (uEnd,w)| ≤ C*(|uEnd|^(2*a+2)+|w|^(m-2)*|uEnd|^(-(1 : ℝ)/2))) →
      (∀ w ∈ Icc wEnd 0, |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ)) (uEnd,w)| ≤ C*(|uEnd|^(3*a+3)+|w|^(m-3)*|uEnd|^(-(1 : ℝ)/2)+|w|^(m-2-m/(a+2))*|uEnd|^(a+1))) →
      (∀ w ∈ Icc wEnd 0, |partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)) (uEnd,w)| ≤ C*(|uEnd|^(a+1)+|w|^(m-1-m/(a+2)))) →
      (∀ w ∈ Icc wEnd 0, |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q))) (uEnd,w)| ≤ C*(|uEnd|^(2*a+2)+|w|^(m-2-m/(a+2)))) →
      (∀ u ∈ Icc uIn uEnd,
        |partialU (strip2 uIn uEnd wEnd) φ (u,wEnd)| ≤ C*|u|^(-1 : ℝ)) →
      ContDiffOn ℝ 3 φ (strip2 uIn uEnd wEnd) ∧
      ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) (strip2 uIn uEnd wEnd) ∧
      ContDiffOn ℝ 4 r (strip2 uIn uEnd wEnd) ∧
      ∀ p ∈ strip2 uIn uEnd wEnd,
        H⁻¹*(|p.1|^(a+2)+|p.2|^(2*m-1)) ≤ partialV (strip2 uIn uEnd wEnd) r p ∧
        partialV (strip2 uIn uEnd wEnd) r p ≤ H*(|p.1|^(a+2)+|p.2|^(2*m-1)) ∧
        H⁻¹*(|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*m-1))) ≤ (Ω p / (partialV (strip2 uIn uEnd wEnd) r p)) ∧
        (Ω p / (partialV (strip2 uIn uEnd wEnd) r p)) ≤ H*(|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*m-1))) ∧
        H⁻¹*|p.1|^a ≤ Ω p ∧ Ω p ≤ H*|p.1|^a ∧
        |partialV (strip2 uIn uEnd wEnd) φ p| ≤ H*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)) p| ≤ H*(|p.1|^(a+1)+|p.2|^(m-1-m/(a+2))) ∧
        |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r) p| ≤ H*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(m-1-m/(a+2))+|p.2|^(2*m-2)) ∧
        |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) p| ≤ H*(|p.1|^(2*a+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q))) p| ≤ H*(|p.1|^(2*a+2)+|p.2|^(m-2-m/(a+2))) ∧
        |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r)) p| ≤ H*(|p.1|^(3*a+4)+|p.1|^(a+2)*|p.2|^(m-2-m/(a+2))+|p.2|^(2*m-3)) ∧
        |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ)) p| ≤ H*(|p.1|^(3*a+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a+2))*|p.1|^(a+1)) ∧
        |partialU (strip2 uIn uEnd wEnd) φ p| ≤ H*|p.1|^(-1 : ℝ) := by
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨R,hR,hR1,F,hF,hScalar⟩ := strip2G_firstScalarRows hK hC (sq_nonneg C) ha hm
  let B1 := max C F
  have hC1 : C ≤ B1 := le_max_left _ _
  have hF1 : F ≤ B1 := le_max_right _ _
  have hB1 : 1 ≤ B1 := hC.trans hC1
  let L1 := B1+(B1^2+|Λ| *B1)*(1+2*K)
  let B2 := max B1 L1
  have h12 : B1 ≤ B2 := le_max_left _ _
  have hL12 : L1 ≤ B2 := le_max_right _ _
  have hB2 : 1 ≤ B2 := hB1.trans h12
  let R2 := 2*(B2^2+B2^3)
  let B3 := max B2 R2
  have h23 : B2 ≤ B3 := le_max_left _ _
  have hR23 : R2 ≤ B3 := le_max_right _ _
  have hB3 : 1 ≤ B3 := hB2.trans h23
  let P2 := B3*(B3^2+8*B3^3*K^2+36*B3^6*K^3)
  let B4 := max B3 P2
  have h34 : B3 ≤ B4 := le_max_left _ _
  have hP24 : P2 ≤ B4 := le_max_right _ _
  have hB4 : 1 ≤ B4 := hB3.trans h34
  let L2 := B4+10*(1+|Λ|)*B4^4*K^3
  let B5 := max B4 L2
  have h45 : B4 ≤ B5 := le_max_left _ _
  have hL25 : L2 ≤ B5 := le_max_right _ _
  have hB5 : 1 ≤ B5 := hB4.trans h45
  let R3 := 5*B5^2+72*B5^3*K^6
  let B6 := max B5 R3
  have h56 : B5 ≤ B6 := le_max_left _ _
  have hR36 : R3 ≤ B6 := le_max_right _ _
  have hB6 : 1 ≤ B6 := hB5.trans h56
  let P3 := B6*(B6^2+80*B6^6*K^5+320*(1+|Λ|)*B6^9*K^5)
  let B7 := max B6 P3
  have h67 : B6 ≤ B7 := le_max_left _ _
  have hP37 : P3 ≤ B7 := le_max_right _ _
  have hB7 : 1 ≤ B7 := hB6.trans h67
  let H := max (C^2) B7
  have h7H : B7 ≤ H := le_max_right _ _
  have hC2H : C^2 ≤ H := le_max_left _ _
  have hH : 1 ≤ H := hB7.trans h7H
  have hCH : C ≤ H := hC1.trans (h12.trans (h23.trans (h34.trans (h45.trans (h56.trans (h67.trans h7H))))))
  have hC2 : C ≤ B2 := hC1.trans h12
  have hC3 : C ≤ B3 := hC2.trans h23
  have hC4 : C ≤ B4 := hC3.trans h34
  have hC5 : C ≤ B5 := hC4.trans h45
  have hC6 : C ≤ B6 := hC5.trans h56
  refine ⟨R,hR,hR1,H,hH,?_⟩
  intro uIn uEnd wEnd Ω r φ hu hEnd hw hCone hWe1 hsol hwidth hwidthPower
    hRadius hrsize hRu hRvLo hRvHi hOmegaLo hOmegaHi hData1 hData2 hData3 hDataL1 hDataL2 hDataU
  let D := strip2 uIn uEnd wEnd
  have up {b d x W : ℝ} (hbd : b ≤ d) (hx : x ≤ b*W) (hW : 0 ≤ W) : x ≤ d*W :=
    hx.trans (mul_le_mul_of_nonneg_right hbd hW)
  have hU (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |p.1| :=
    abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have hU1 (p : ℝ × ℝ) (hp : p ∈ D) : |p.1| ≤ 1 := by
    have HI := hCone.trans hR1
    rw [abs_of_neg (hu.trans hEnd)] at HI
    rw [abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.1,HI]
  have hW1 (p : ℝ × ℝ) (hp : p ∈ D) : |p.2| ≤ 1 := by
    have HW : |p.2| ≤ |wEnd| := by
      rw [abs_of_nonpos hp.2.2.2,abs_of_neg hw]
      linarith only [hp.2.2.1]
    exact HW.trans hWe1
  have hrpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < r p := by
    have E := lt_of_lt_of_le (hU p hp) (hRadius p hp)
    exact (mul_pos_iff.mp E).resolve_right (by intro h; linarith only [h.1,hC]) |>.2
  have radius {b : ℝ} (hb : C ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) : |p.1| ≤ b*r p :=
    (hRadius p hp).trans (mul_le_mul_of_nonneg_right hb (hrpos p hp).le)
  have rsize {b : ℝ} (hb : C ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) : r p ≤ b*|p.1| :=
    up hb (hrsize p hp) (abs_nonneg _)
  have ru {b : ℝ} (hb : C ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) : |partialU D r p| ≤ b :=
    (hRu p hp).trans hb
  have rvpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < partialV D r p := by
    have hUp := hU p hp
    have hCp : 0 < C := by linarith only [hC]
    apply lt_of_lt_of_le _ (hRvLo p hp)
    positivity
  have rv {b : ℝ} (hb : C ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialV D r p| ≤ b*(|p.1|^(a+2)+|p.2|^(2*m-1)) := by
    rw [abs_of_pos (rvpos p hp)]
    exact up hb (hRvHi p hp) (by positivity)
  have omega {b : ℝ} (hb : C ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) : Ω p ≤ b*|p.1|^a :=
    up hb (hOmegaHi p hp) (by positivity)
  have omegaAbs {b : ℝ} (hb : C ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) : |Ω p| ≤ b*|p.1|^a := by
    rw [abs_of_pos (hsol.2.2.2.2.2.1 p hp)]
    exact omega hb p hp
  have hX : ∀ w ∈ Icc wEnd 0,
      |Real.sqrt (r (uEnd,w))*partialV D φ (uEnd,w)| ≤
        C^2*(|uEnd|^(a+(3 : ℝ)/2)+|w|^(m-1)) := by
    intro w hw'
    have hp : (uEnd,w) ∈ D := ⟨hu.le,le_rfl,hw'⟩
    exact (strip2G_scalarEdgeWeights (abs_pos.mpr hEnd.ne) hC
      (hrsize _ hp)).1 (hData1 w hw')
  have hY : ∀ u ∈ Icc uIn uEnd,
      |Real.sqrt (r (u,wEnd))*partialU D φ (u,wEnd)| ≤ C^2*|u|^(-(1 : ℝ)/2) := by
    intro u hu'
    have hp : (u,wEnd) ∈ D := ⟨hu'.1,hu'.2,le_rfl,hw.le⟩
    exact (strip2G_scalarEdgeWeights (W := (0 : ℝ)) (a := a) (m := m)
      (hU _ hp) hC (hrsize _ hp)).2 (hDataU u hu')
  have SF := hScalar hu hEnd hw hCone hsol hrpos hwidth hRadius hRu (rv le_rfl) hX hY
  have fv1 (p : ℝ × ℝ) (hp : p ∈ D) := up hF1 (SF p hp).1 (by positivity)
  have fu1 (p : ℝ × ℝ) (hp : p ∈ D) := up hF1 (SF p hp).2 (by positivity)
  have LL1 := strip2G_firstLapseBound hsol hEnd (by linarith : 0 ≤ a) hm
    (by linarith : 0 ≤ K) (by linarith : 0 ≤ B1) hwidthPower fu1 fv1 (omega hC1)
    (fun w hw' => up hC1 (hDataL1 w hw') (by positivity))
  have ll2 (p : ℝ × ℝ) (hp : p ∈ D) := up hL12 (LL1 p hp) (by positivity)
  have fv2 (p : ℝ × ℝ) (hp : p ∈ D) := up h12 (fv1 p hp) (by positivity)
  have fu2 (p : ℝ × ℝ) (hp : p ∈ D) := up h12 (fu1 p hp) (by positivity)
  have RR2 (p : ℝ × ℝ) (hp : p ∈ D) := strip2G_radiusSecondBound hsol hp
    (hU p hp) (hU1 p hp) (hW1 p hp) (by linarith : 0 ≤ a) hm
    (by linarith : 0 ≤ B2) (rv hC2 p hp) (ll2 p hp)
    (by rw [abs_of_pos (hrpos p hp)]; exact rsize hC2 p hp) (fv2 p hp)
  have rr3 (p : ℝ × ℝ) (hp : p ∈ D) := up hR23 (RR2 p hp) (by positivity)
  have fv3 (p : ℝ × ℝ) (hp : p ∈ D) := up h23 (fv2 p hp) (by positivity)
  have fu3 (p : ℝ × ℝ) (hp : p ∈ D) := up h23 (fu2 p hp) (by positivity)
  have FF2 := strip2G_scalarSecondBound hu hEnd hw (hCone.trans hR1) hWe1 hsol
    ha hm hK hB3 hrpos hwidthPower (radius hC3) (rsize hC3) (ru hC3) (rv hC3)
    rr3 fu3 fv3 (fun w hw' => up hC3 (hData2 w hw') (by positivity))
  have ff4 (p : ℝ × ℝ) (hp : p ∈ D) := up hP24 (FF2 p hp) (by positivity)
  have fv4 (p : ℝ × ℝ) (hp : p ∈ D) := up h34 (fv3 p hp) (by positivity)
  have fu4 (p : ℝ × ℝ) (hp : p ∈ D) := up h34 (fu3 p hp) (by positivity)
  have ll4 (p : ℝ × ℝ) (hp : p ∈ D) := up (h23.trans h34) (ll2 p hp) (by positivity)
  have LL2 := strip2G_secondLapseBound hu hEnd hw (hCone.trans hR1) hWe1 hsol
    ha hm hK hB4 hrpos hwidthPower (radius hC4) (ru hC4) (rv hC4) fu4 fv4 ff4
    (omega hC4) ll4 (fun w hw' => up hC4 (hDataL2 w hw') (by positivity))
  have lll5 (p : ℝ × ℝ) (hp : p ∈ D) := up hL25 (LL2 p hp) (by positivity)
  have fv5 (p : ℝ × ℝ) (hp : p ∈ D) := up h45 (fv4 p hp) (by positivity)
  have ff5 (p : ℝ × ℝ) (hp : p ∈ D) := up h45 (ff4 p hp) (by positivity)
  have ll5 (p : ℝ × ℝ) (hp : p ∈ D) := up h45 (ll4 p hp) (by positivity)
  have rr5 (p : ℝ × ℝ) (hp : p ∈ D) := up (h34.trans h45) (rr3 p hp) (by positivity)
  have wid (p : ℝ × ℝ) (hp : p ∈ D) :
      |p.2|^(m/(a+2)) ≤ K*|p.1|^((1 : ℝ)/2) := by
    have HW : |p.2| ≤ |wEnd| := by
      rw [abs_of_nonpos hp.2.2.2,abs_of_neg hw]
      linarith only [hp.2.2.1]
    have HT : |uEnd| ≤ |p.1| := by
      rw [abs_of_neg hEnd,abs_of_neg (hp.2.1.trans_lt hEnd)]
      linarith only [hp.2.1]
    exact ((Real.rpow_le_rpow (abs_nonneg _) HW (by positivity : 0 ≤ m/(a+2))).trans hwidthPower).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) HT (by norm_num)) (by linarith : 0 ≤ K))
  have RR3 (p : ℝ × ℝ) (hp : p ∈ D) := strip2G_radiusThirdBound hsol hp
    (hU p hp) (hU1 p hp) (hW1 p hp) ha hm hK (by linarith : 0 ≤ B5) (wid p hp)
    (rv hC5 p hp) (rr5 p hp) (ll5 p hp) (lll5 p hp)
    (by rw [abs_of_pos (hrpos p hp)]; exact rsize hC5 p hp) (fv5 p hp) (ff5 p hp)
  have rrr6 (p : ℝ × ℝ) (hp : p ∈ D) := up hR36 (RR3 p hp) (by positivity)
  have rr6 (p : ℝ × ℝ) (hp : p ∈ D) := up h56 (rr5 p hp) (by positivity)
  have fv6 (p : ℝ × ℝ) (hp : p ∈ D) := up h56 (fv5 p hp) (by positivity)
  have ff6 (p : ℝ × ℝ) (hp : p ∈ D) := up h56 (ff5 p hp) (by positivity)
  have fu6 (p : ℝ × ℝ) (hp : p ∈ D) := up (h45.trans h56) (fu4 p hp) (by positivity)
  have FF3 := strip2G_scalarThirdBound hu hEnd hw (hCone.trans hR1) hWe1 hsol
    ha hm hK hB6 hrpos hwidthPower (radius hC6) (rsize hC6) (ru hC6) (rv hC6)
    rr6 rrr6 fu6 fv6 ff6 (omegaAbs hC6)
    (fun w hw' => up hC6 (hData3 w hw') (by positivity))
  obtain ⟨hf,hl,hr⟩ := strip2G_regularity hsol
  refine ⟨hf,hl,hr,?_⟩
  intro p hp
  have hHp : 0 < H := by linarith only [hH]
  have hCp : 0 < C := by linarith only [hC]
  have hInv : H⁻¹ ≤ C⁻¹ := inv_anti₀ hCp hCH
  have hInv2 : H⁻¹ ≤ (C^2)⁻¹ := inv_anti₀ (sq_pos_of_pos hCp) hC2H
  have HG := strip2G_lapseQuotientBounds hCp (Real.rpow_pos_of_pos (hU p hp) a)
    (by have := hU p hp; positivity : 0 < |p.1|^(a+2)+|p.2|^(2*m-1))
    (hRvLo p hp) (hRvHi p hp) (hOmegaLo p hp) (hOmegaHi p hp)
  refine ⟨(mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hRvLo p hp),
    up hCH (hRvHi p hp) (by positivity),
    (mul_le_mul_of_nonneg_right hInv2 (by positivity)).trans HG.2.1,
    up hC2H HG.2.2 (by positivity),
    (mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hOmegaLo p hp),
    omega hCH p hp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact up (h12.trans (h23.trans (h34.trans (h45.trans (h56.trans (h67.trans h7H)))))) (fv1 p hp) (by positivity)
  · exact up (h23.trans (h34.trans (h45.trans (h56.trans (h67.trans h7H))))) (ll2 p hp) (by positivity)
  · exact up (h34.trans (h45.trans (h56.trans (h67.trans h7H)))) (rr3 p hp) (by positivity)
  · exact up (h45.trans (h56.trans (h67.trans h7H))) (ff4 p hp) (by positivity)
  · exact up (h56.trans (h67.trans h7H)) (lll5 p hp) (by positivity)
  · exact up (h67.trans h7H) (rrr6 p hp) (by positivity)
  · exact up (hP37.trans h7H) (FF3 p hp) (by positivity)
  · exact up (h67.trans h7H) (fu6 p hp) (by positivity)

end CriticalCollapse.RrChainD
