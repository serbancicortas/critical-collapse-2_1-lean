module

public import CriticalCollapse.Proofs.RrChainD.GUniformDerivation
public import CriticalCollapse.Proofs.RrChainD.JThirdTransport
public import CriticalCollapse.Proofs.RrChainD.JFourthRadius

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull

/-- Analytic closure supporting STRIP2-J (STRIP2-CLOSE sections 4--5):
from an actual C3 solution, zeroth-order coefficients and raw outgoing
and permitted incoming edge data, derive joint REG and both J3/J4 rows.
Every G row is proved internally. One cutoff and one coefficient precede
all fields and both cone scales; C is a standing data parameter and both
T losses remain explicit. Source construction/chart realization and
source-data estimates are still required for a full graph export. -/
theorem strip2J_uniformAnalyticClosure {Λ a m K C delta : ℝ}
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) (hK : 1 ≤ K) (hC : 1 ≤ C) (hd : 0 ≤ delta) :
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
      (∀ w ∈ Icc wEnd 0,
        |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)))) (uEnd,w)| ≤
          C*|uEnd|^(-delta)*(|uEnd|^(3*a+3)+|w|^(m-2-m/(a+2))+|w|^(m-3)*|uEnd|^(-(1 : ℝ)/2))) →
      ContDiffOn ℝ 3 φ (strip2 uIn uEnd wEnd) ∧
      ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) (strip2 uIn uEnd wEnd) ∧
      ContDiffOn ℝ 4 r (strip2 uIn uEnd wEnd) ∧
      ∀ p ∈ strip2 uIn uEnd wEnd,
        |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)))) p| ≤
          H*|uEnd|^(-delta)*(|p.1|^(3*a+3)+|p.2|^(m-2-m/(a+2))+|p.2|^(m-3)*|uEnd|^(-(1 : ℝ)/2)) ∧
        |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r))) p| ≤
          H*|uEnd|^(-delta)*(|p.1|^(4*a+5)+|p.1|^(a+2)*|p.2|^(m-2-m/(a+2))+|p.2|^(m-3)+
            (|p.1|^(a+2)+|p.2|^(2*m-1))*|p.2|^(m-3)*|uEnd|^(-(1 : ℝ)/2)) := by
  obtain ⟨R,hR,hR1,G,hG,hRows⟩ := strip2G_uniformAnalyticClosure ha hm hK hC
  let B := max C G
  have hCB : C ≤ B := le_max_left _ _
  have hGB : G ≤ B := le_max_right _ _
  have hB : 1 ≤ B := hC.trans hCB
  let J3 := B+768*(1+|Λ|)*B^6*K^5
  have hBJ : B ≤ J3 := by
    dsimp only [J3]
    have : 0 ≤ 768*(1+|Λ|)*B^6*K^5 := by positivity
    linarith only [this]
  have hJ3 : 1 ≤ J3 := hB.trans hBJ
  let J4 := 89*J3^3*K^2
  let H := max J3 J4
  have hJH : J3 ≤ H := le_max_left _ _
  have h4H : J4 ≤ H := le_max_right _ _
  refine ⟨R,hR,hR1,H,hJ3.trans hJH,?_⟩
  intro uIn uEnd wEnd Ω r φ hu hEnd hw hCone hWe1 hsol hwidth hwidthPower
    hRadius hrsize hRu hRvLo hRvHi hOmegaLo hOmegaHi hData1 hData2 hData3 hDataL1 hDataL2 hDataU hDataL3
  obtain ⟨hf,hl,hr,HG⟩ := hRows hu hEnd hw hCone hWe1 hsol hwidth hwidthPower
    hRadius hrsize hRu hRvLo hRvHi hOmegaLo hOmegaHi hData1 hData2 hData3 hDataL1 hDataL2 hDataU
  let D := strip2 uIn uEnd wEnd
  have up {b d x W : ℝ} (hbd : b ≤ d) (hx : x ≤ b*W) (hW : 0 ≤ W) : x ≤ d*W :=
    hx.trans (mul_le_mul_of_nonneg_right hbd hW)
  have hU (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |p.1| :=
    abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have hIn1 : |uIn| ≤ 1 := hCone.trans hR1
  have hU1 (p : ℝ × ℝ) (hp : p ∈ D) : |p.1| ≤ 1 := by
    rw [abs_of_neg (hu.trans hEnd)] at hIn1
    rw [abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.1,hIn1]
  have hTU (p : ℝ × ℝ) (hp : p ∈ D) : |uEnd| ≤ |p.1| := by
    rw [abs_of_neg hEnd,abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.2.1]
  have hW (p : ℝ × ℝ) (hp : p ∈ D) : |p.2| ≤ |wEnd| := by
    rw [abs_of_nonpos hp.2.2.2,abs_of_neg hw]
    linarith only [hp.2.2.1]
  have hrpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < r p := by
    have E := lt_of_lt_of_le (hU p hp) (hRadius p hp)
    exact (mul_pos_iff.mp E).resolve_right (by intro h; linarith only [h.1,hC]) |>.2
  have rad {b : ℝ} (hb : C ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) : |p.1| ≤ b*r p :=
    (hRadius p hp).trans (mul_le_mul_of_nonneg_right hb (hrpos p hp).le)
  have rvpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < partialV D r p := by
    have hUp := hU p hp
    have hCp : 0 < C := by linarith only [hC]
    apply lt_of_lt_of_le _ (hRvLo p hp)
    positivity
  have rv {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialV D r p| ≤ b*(|p.1|^(a+2)+|p.2|^(2*m-1)) := by
    rw [abs_of_pos (rvpos p hp)]
    exact up hb (HG p hp).2.1 (by positivity)
  have p1 {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :=
    up hb (HG p hp).2.2.2.2.2.2.1 (by positivity)
  have l1 {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :=
    up hb (HG p hp).2.2.2.2.2.2.2.1 (by positivity)
  have r2 {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :=
    up hb (HG p hp).2.2.2.2.2.2.2.2.1 (by positivity)
  have p2 {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :=
    up hb (HG p hp).2.2.2.2.2.2.2.2.2.1 (by positivity)
  have l2 {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :=
    up hb (HG p hp).2.2.2.2.2.2.2.2.2.2.1 (by positivity)
  have r3 {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :=
    up hb (HG p hp).2.2.2.2.2.2.2.2.2.2.2.1 (by positivity)
  have p3 {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :=
    up hb (HG p hp).2.2.2.2.2.2.2.2.2.2.2.2.1 (by positivity)
  have pu {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) :=
    up hb (HG p hp).2.2.2.2.2.2.2.2.2.2.2.2.2 (by positivity)
  have omega {b : ℝ} (hb : G ≤ b) (p : ℝ × ℝ) (hp : p ∈ D) : |Ω p| ≤ b*|p.1|^a := by
    rw [abs_of_pos (hsol.2.2.2.2.2.1 p hp)]
    exact up hb (HG p hp).2.2.2.2.2.1 (by positivity)
  have JL := strip2J_thirdLapseBound hu hEnd hw hIn1 hWe1 hsol ha hm hK hB hd
    hwidthPower (rad hCB) (fun p hp => (hRu p hp).trans hCB) (rv hGB) (r2 hGB)
    (pu hGB) (p1 hGB) (p2 hGB) (p3 hGB) (omega hGB) (l1 hGB) (l2 hGB)
    (fun w hw' => up (mul_le_mul_of_nonneg_right hCB (by positivity))
      (hDataL3 w hw') (by positivity))
  have hGJ : G ≤ J3 := hGB.trans hBJ
  have hCJ : C ≤ J3 := hCB.trans hBJ
  refine ⟨hf,hl,hr,?_⟩
  intro p hp
  have width : |p.2|^(m/(a+2)) ≤ K*|p.1|^((1 : ℝ)/2) :=
    ((Real.rpow_le_rpow (abs_nonneg _) (hW p hp) (by positivity)).trans hwidthPower).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (hTU p hp) (by norm_num)) (by linarith))
  have JR := strip2J_fourthRadiusBound hsol hp (abs_pos.mpr hEnd.ne) (hTU p hp)
    (hU1 p hp) ((hW p hp).trans hWe1) ha hm hK hJ3 hd width
    (by rw [abs_of_pos (hrpos p hp)]; exact up hCJ (hrsize p hp) (abs_nonneg _))
    (rv hGJ p hp) (r2 hGJ p hp) (r3 hGJ p hp) (p1 hGJ p hp) (p2 hGJ p hp)
    (p3 hGJ p hp) (l1 hGJ p hp) (l2 hGJ p hp) (JL p hp)
  constructor
  · exact up (mul_le_mul_of_nonneg_right hJH (by positivity)) (JL p hp) (by positivity)
  · exact up (mul_le_mul_of_nonneg_right h4H (by positivity)) JR (by positivity)

end CriticalCollapse.RrChainD
