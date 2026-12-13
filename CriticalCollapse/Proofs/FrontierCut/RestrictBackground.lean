module

public import CriticalCollapse.Proofs.FrontierCut.RestrictInterior
public import CriticalCollapse.Proofs.FrontierCut.RestrictCone
public import CriticalCollapse.Proofs.FrontierCut.RestrictExterior
public import CriticalCollapse.Proofs.FrontierCut.PaperEstimates
public import CriticalCollapse.Proofs.CovRootA.SelectedRegionIReuse
public import CriticalCollapse.Proofs.CovRootA.RegionIInterior
public import CriticalCollapse.Proofs.CovRootA.InteriorRatio
public import CriticalCollapse.Proofs.B0ChainC.SelectedInputs

@[expose] public section

namespace CriticalCollapse.FrontierCut

open Set B0 B0x287 Elem CovRootA P51x289
open scoped ContDiff

/-- Graph node COV-RESTRICT-BG (COVERING L.99–110). A single solution of
Prop. 5.1 supplies every restricted cone. The Region I and II estimates
and the two cone and exterior coefficients are fixed before choosing a cone. -/
theorem covRestrictBg_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar CI CH CE C3 C4 : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CI ∧ 1 ≤ CH ∧
      1 ≤ CE ∧ 0 < C3 ∧ 0 < C4 ∧
    let κ := kappaLN n (b0c n) Λ
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ ΩBG rBG φBG Ω r φ ΩV rV φV ΩE rE φE : ℝ × ℝ → ℝ,
    ∃ B : ExteriorBackground 3 n Λ κ CH uIn,
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) ΩBG rBG φBG ∧
    (EqOn ΩBG ΩV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn rBG rV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn φBG φV (toUV n '' B0.regionII n Λ uIn)) ∧
    (EqOn (paperLapse n ΩBG) Ω (B0.regionI n Λ uIn) ∧
      EqOn (fun p => rBG (toUV n p)) r (B0.regionI n Λ uIn) ∧
      EqOn (fun p => φBG (toUV n p)) φ (B0.regionI n Λ uIn)) ∧
    (EqOn ΩBG ΩE (regionExt uIn V0) ∧ EqOn rBG rE (regionExt uIn V0) ∧
      EqOn φBG φE (regionExt uIn V0)) ∧
    B.domain = (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) ∧
    (EqOn ΩBG B.lapse B.domain ∧ EqOn rBG B.radius B.domain ∧ EqOn φBG B.scalar B.domain) ∧
    ∀ u1 ∈ Ico uIn 0,
    ∃ B₁ : ExteriorBackground 3 n Λ κ CH u1,
    IsDoubleNullSolution 3 Λ (b0P n u1 V0) ΩBG rBG φBG ∧
    ( let RI := B0.regionI n Λ u1;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω r φ) ∧
      ContDiffOn ℝ ∞ Ω RI ∧ ContDiffOn ℝ ∞ r RI ∧ ContDiffOn ℝ ∞ φ RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ t ∈ Ico u1 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI r p = -(1/2) ∧
        hawkingMass Λ RI Ω r p = 0)) ∧
    ( let RI := B0.regionI n Λ u1;
      let R := B0.regionII n Λ u1;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve (b0c n) Λ v,v)) *
          partialV RI φ (uCurve (b0c n) Λ v,v) /
          partialV RI r (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φ (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω r φ) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*Ω p ∧
        rV (toUV n p) = r p ∧ φV (toUV n p) = φ p) ∧
      (∀ i, ∀ u ∈ Ico u1 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU RI (X1 i) (u,b0vC n Λ u) = partialU R (X2 i) (u,b0vC n Λ u) ∧
        partialV RI (X1 i) (u,b0vC n Λ u) = partialV R (X2 i) (u,b0vC n Λ u)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext RV (coneC0minus u1) (reg41PureVWord RV j φV) ∧
        Reg41Ext RV (coneC0minus u1) (reg41PureVWord RV j l)) ∧
      (∀ p ∈ RV,
        CI⁻¹* |p.1| ≤ rV p ∧ rV p ≤ CI* |p.1| ∧
        CI⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ CI*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        CI⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ CI* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ CI* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ CI* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ CI* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ CI* |p.1|^2 ∧
        |dU (dU rV) p| ≤ CI* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ CI* |p.1|^q ∧
        |dV φV p| ≤ CI * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ CI * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ CI * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ CI * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ CI * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ CI * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ CI * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ CI * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ CI * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ CI * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ CI * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ CI * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ CI * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) ∧
      (∀ p ∈ R,
        |partialV R r p - dvRA (b0c n) Λ p| ≤
          CI*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          CI* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φ (B0.curveC n Λ u1) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ u1 p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))) ∧
    (IsDoubleNullSolution 3 Λ (regionExt u1 V0) ΩE rE φE ∧
      EqOn ΩE B₁.lapse (coneC0minus u1) ∧ EqOn rE B₁.radius (coneC0minus u1) ∧
      EqOn φE B₁.scalar (coneC0minus u1) ∧
      ∀ p ∈ regionExt u1 V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt u1 V0) φE p| ∧
        |partialU (regionExt u1 V0) φE p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j] φE) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j - 1]
            (partialU (regionExt u1 V0) (partialV (regionExt u1 V0) φE))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |rE p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt u1 V0) rE p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt u1 V0) rE p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * (|κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt u1 V0))^[i] rE) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt u1 V0) rE p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt u1 V0))^[i - 1]
            (partialU (regionExt u1 V0) (partialV (regionExt u1 V0) rE))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ ΩE p ∧ ΩE p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt u1 V0) ΩE p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j] (fun q => Real.log (ΩE q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j - 1]
            (partialU (regionExt u1 V0)
              (partialV (regionExt u1 V0) (fun q => Real.log (ΩE q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) ∧
    (B₁.domain = (toUV n '' B0.regionII n Λ u1 ∪ coneC0minus u1) ∧
      B₁.lapse = B.lapse ∧ B₁.radius = B.radius ∧ B₁.scalar = B.scalar) ∧
    (let R := B0.regionI n Λ u1
      let γ : ℝ × ℝ → ℝ := fun p => Ω p / partialV R r p
      let α := b0alpha n
      ∀ p ∈ R,
        |γ p - garfinkleGamma (b0c n) p| ≤
          C3 * (|p.1| ^ ((2 - α) / 2) * |garfinkleGamma (b0c n) p|) ∧
        C3⁻¹ * |garfinkleGamma (b0c n) p| ≤ |γ p| ∧
        |γ p| ≤ C3 * |garfinkleGamma (b0c n) p| ∧
        |r p - garfinkleR p| ≤ C3 * (|p.1| ^ ((2 - α) / 2) * |p.2 - p.1|) ∧
        C3⁻¹ * (|p.1| - |p.2|) ≤ r p ∧ r p ≤ C3 * (|p.1| - |p.2|) ∧
        |partialV R r p - partialV R garfinkleR p| ≤
          C3 * (r p ^ 2 * |p.1 / p.2| ^ (b0c n ^ 2)) ∧
        |partialV R r p - partialV R garfinkleR p| ≤ C3 * |p.1| ^ (2 - α) ∧
        r p ^ 2 * |p.1 / p.2| ^ (b0c n ^ 2) ≤
          (C3 ^ 2 * b0K n Λ ^ (-(b0c n ^ 2))) * |p.1| ^ (2 - α)) ∧
    (let D := b0D u1
      let rp := fun p => rBG (toUV n p)
      let γ := fun p => paperLapse n ΩBG p / partialV D rp p
      let q := b0c n ^ 2
      let γB := fun p : ℝ × ℝ =>
        ((4 : ℝ) ^ (2 * q - 1 / 2) * |p.2| ^ q * |p.1| ^ (-q) +
          |Λ| / (4 * (q + 2)) * |p.1| ^ 2)⁻¹
      (∀ p ∈ B0.regionII n Λ u1,
        C4⁻¹ * (|p.2| ^ q * |p.1| ^ (-q) + |p.1| ^ 2)⁻¹ ≤ γ p ∧
        γ p ≤ C4 * (|p.2| ^ q * |p.1| ^ (-q) + |p.1| ^ 2)⁻¹ ∧
        C4⁻¹ * (1 + |p.1| ^ (q + 2) * |p.2| ^ (-q)) ≤ partialV D rp p ∧
        partialV D rp p ≤ C4 * (1 + |p.1| ^ (q + 2) * |p.2| ^ (-q)) ∧
        C4⁻¹ * (|p.1| ^ q * |p.2| ^ (-q)) ≤ paperLapse n ΩBG p ∧
        paperLapse n ΩBG p ≤ C4 * (|p.1| ^ q * |p.2| ^ (-q)) ∧
        |rp p - -p.1 / 2| ≤ C4 * |p.1| ^ (q + 2) ∧
        |partialU D rp p + 1 / 2| ≤ C4 * |p.1| ^ 2 ∧
        |γ p - γB p| ≤ C4 * (|γB p| * |p.1| ^ (2 - b0alpha n)) ∧
        |γ p - gammaA (b0c n) Λ p| ≤ C4 * (|gammaA (b0c n) Λ p| * |p.1| ^ (2 - b0alpha n))) ∧
      (let P := toUV n '' B0.regionII n Λ u1 ∪ coneC0minus u1
       ∀ u ∈ Ico u1 0,
         |ΩBG (u,0) / partialV P rBG (u,0) - 4 * (q + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| ≤
           C4 * (|4 * (q + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| * |u| ^ (2 - b0alpha n)))) ∧
    (let D := toUV n '' B0.regionII n Λ u1
     let q := b0c n ^ 2
     let γ := fun p => ΩV p / partialV D rV p
     ∀ p ∈ D,
       (CI ^ 2)⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-q))⁻¹ ≤ γ p ∧
       γ p ≤ CI ^ 2 * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-q))⁻¹) := by
  obtain ⟨UE, Vstar, CI, CH, CE, hUE, hVstar, hCI, hCH, hCE, hSource⟩ :=
    B0ChainANinth.b0In51_source n hn Λ hΛ
  obtain ⟨US, hUS, hAssemble⟩ := B0ChainC.b0Sol_withAgreements_of_full_in41_in51
    n hn Λ CI CE hΛ hCI
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := covRestrictBg_regionI_selectedReuse hn hΛ
  obtain ⟨U4,hU4,C4,hC4,H4⟩ := covRestrictPaperEstimates n hn Λ hΛ
  let κ := kappaLN n (b0c n) Λ
  let w := b0c n ^ 2 + 1
  let UP := (1 / (2 * b0K n Λ)) ^ (1 / w)
  let UR := (1 / (4 * CE)) ^ (1 / w)
  have hK := b0K_pos n hΛ
  have hw : 0 < w := by dsimp [w]; positivity
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  have hUP : 0 < UP := Real.rpow_pos_of_pos (by positivity) _
  have hUR : 0 < UR := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min UE (min US (min U3 (min U4 (min UP UR)))), Vstar, CI, CH, CE, C3, C4,
    lt_min hUE (lt_min hUS (lt_min hU3 (lt_min hU4 (lt_min hUP hUR)))), hVstar, hCI,
    hCH,hCE,hC3,hC4,?_⟩
  intro _ uIn V0 hu huIn hV0 hWidth
  have huE := hu.trans (min_le_left _ _)
  have huS := (hu.trans (min_le_right _ _)).trans (min_le_left _ _)
  have huRest := (hu.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hu3 := huRest.trans (min_le_left _ _)
  have huRem := huRest.trans (min_le_right _ _)
  have hu4 := huRem.trans (min_le_left _ _)
  have huP := (huRem.trans (min_le_right _ _)).trans (min_le_left _ _)
  have huR := (huRem.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1 := by
    have hPow := Real.rpow_le_rpow (abs_nonneg uIn) huP hw.le
    have hBase : 0 ≤ 1 / (2 * b0K n Λ) := by positivity
    have hEval : UP ^ w = 1 / (2 * b0K n Λ) := by
      simpa only [UP,one_div] using Real.rpow_inv_rpow hBase hw.ne'
    rw [hEval] at hPow
    have h := mul_le_mul_of_nonneg_left hPow hK.le
    have hHalf : b0K n Λ * (1 / (2 * b0K n Λ)) = 1 / 2 := by field_simp
    rw [hHalf] at h
    exact h.trans_lt (by norm_num)
  obtain ⟨Ω,r,φ,ΩV,rV,φV,h31,h41,B,hD,eΩ,er,eφ,ΩE,rE,φE,hse,hzero,hrows⟩ :=
    hSource uIn V0 huE huIn hV0 hWidth
  obtain ⟨Ωb,rb,φb,he,hs,hConsumer⟩ := hAssemble uIn huIn huS hP1 V0 hV0
    Ω r φ Ω r φ ΩV rV φV h31 h41
  have hsB : IsDoubleNullSolution 3 Λ (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn)
      B.lapse B.radius B.scalar := hD ▸ B.solution
  have eo := B0ChainA.reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.1.continuousOn hs.2.2.1.continuousOn (fun p hp => (eΩ hp).trans (he.1 hp).symm)
  have err := B0ChainA.reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.2.1.continuousOn hs.2.2.2.1.continuousOn (fun p hp => (er hp).trans (he.2.1 hp).symm)
  have ep := B0ChainA.reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.2.2.1.continuousOn hs.2.2.2.2.1.continuousOn (fun p hp => (eφ hp).trans (he.2.2 hp).symm)
  have hZero : ∀ u ∈ Ico uIn 0, ΩE (u,0) = Ωb (u,0) ∧ rE (u,0) = rb (u,0) ∧ φE (u,0) = φb (u,0) := by
    intro u hu
    have hp : (u,0) ∈ toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn := Or.inr ⟨hu.1,hu.2,rfl⟩
    exact ⟨(hzero u hu).1.trans (eo hp), (hzero u hu).2.1.trans (err hp), (hzero u hu).2.2.trans (ep hp)⟩
  obtain ⟨ΩBG,rBG,φBG,eII,eI,eExterior,hSOL⟩ := hConsumer ΩE rE φE ⟨hse,hZero,hrows⟩
  have hDE : regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [regionExt, mem_ofPred_eq, mem_prod, mem_Ico, mem_Icc]
    tauto
  have hse' : IsDoubleNullSolution 3 Λ (regionExt uIn V0) ΩE rE φE := hDE.symm ▸ hse
  have eE : EqOn ΩBG ΩE (regionExt uIn V0) ∧ EqOn rBG rE (regionExt uIn V0) ∧
      EqOn φBG φE (regionExt uIn V0) := hDE.symm ▸ eExterior
  have hr0 (p : ℝ × ℝ) (hp : p ∈ regionExt uIn V0) : rE p ≠ 0 := by
    have habs : |p.1| ≤ |uIn| := by rw [abs_of_neg hp.2.1, abs_of_neg huIn]; linarith [hp.1]
    have hRpow := Real.rpow_le_rpow (abs_nonneg p.1) (habs.trans huR) hw.le
    have hBase : 0 ≤ 1 / (4 * CE) := by positivity
    have hEval : UR ^ w = 1 / (4 * CE) := by
      simpa only [UR,one_div] using Real.rpow_inv_rpow hBase hw.ne'
    rw [hEval] at hRpow
    have hProd := mul_le_mul_of_nonneg_left hRpow hCEpos.le
    have hEq : CE * (1 / (4 * CE)) = 1 / 4 := by field_simp
    rw [hEq] at hProd
    have hH5 := (hrows p (hDE ▸ hp)).2.2.2.2.2.2.1
    have hpAbs : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    have hErr := mul_le_mul_of_nonneg_right hProd hpAbs.le
    have hExp : |p.1| ^ (b0c n ^ 2 + 2) = |p.1| ^ w * |p.1| := by
      dsimp only [w]
      rw [show b0c n ^ 2 + 2 = (b0c n ^ 2 + 1) + 1 by ring, Real.rpow_add hpAbs, Real.rpow_one]
    change |rE p - -p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) at hH5
    rw [hExp, ← mul_assoc, ← abs_of_neg hp.2.1] at hH5
    have hLow := neg_abs_le (rE p - |p.1| / 2)
    have hpR : 0 < rE p := by linarith only [hH5, hLow, hErr, hpAbs]
    exact hpR.ne'
  have huIn3 : uIn ∈ Ico (-U3) 0 := by
    rw [abs_of_neg huIn] at hu3
    exact ⟨by linarith, huIn⟩
  have huIn4 : uIn ∈ Ico (-U4) 0 := by
    rw [abs_of_neg huIn] at hu4
    exact ⟨by linarith, huIn⟩
  have hRegionI := H3 uIn huIn3 hP1 Ω r φ h31.1 h31.2.2.2.2.1
  have hIrows := covRestrictBg_regionIInterior_of_selected hn hΛ hC3 huIn hP1 hRegionI
  have hIIrows := H4 huIn4 hV0 hP1 hSOL
  have ePaperLapse : EqOn (paperLapse n ΩBG) Ω (B0.regionI n Λ uIn) := by
    let RI := B0.regionI n Λ uIn
    have hRI : RI = Ri211.regionK (b0c n ^ 2) (b0K n Λ) uIn := by
      dsimp only [RI]
      rw [B0in286.b0RegionI_eq_regionI hn, Ria279.regionI_eq_regionK (sq_pos_of_pos (b0Par_c_pos n hn))]
      rfl
    have hRID : RI ⊆ b0D uIn := fun p hp =>
      ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (b0vC_neg n hΛ hp.2.1)⟩
    have hPaper := covPaperCentre_fromSolution_of_inputs hn huIn hV0 hSOL
    have hMon := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hSOL
    have hCenter := h31.2.2.2.2.1
    intro p hp
    have hTri : CentreExt.centreTriangle p.1 p.2 ⊆ RI := by
      rw [hRI]
      exact Ri211.riaEs_region_triangle (sq_nonneg _) hK (hRI ▸ hp)
    have h := Gcc258.gtContC_compareAt hΛ (hPaper.1 2 le_rfl) (h31.1 2 le_rfl)
      (hRID hp).2.1 (hTri.trans hRID) hTri
      (fun q hq hlt => (half_pos (sub_pos.mpr hlt)).trans_le (hMon q hq).2.2)
      (fun q hq hlt => lt_of_le_of_ne (hCenter.1 q hq).1
        (Ne.symm (fun hz => hlt.ne ((hCenter.1 q hq).2.mp hz))))
      (fun t ht => hPaper.2 t ⟨hp.1.trans ht.1,ht.2.trans_lt (hRID hp).2.2⟩)
      (fun t ht => by
        have htRI : (t,t) ∈ RI := hTri ⟨ht.1,le_rfl,ht.2⟩
        have htC := hCenter.2 _ htRI rfl
        exact ⟨(hCenter.1 _ htRI).2.mpr rfl,htC.1,htC.2.2.2.2.1,htC.2.1⟩)
    exact h.1
  have ePast (p : ℝ × ℝ) (hp : p ∈ B.domain) :
      ΩBG p = B.lapse p ∧ rBG p = B.radius p ∧ φBG p = B.scalar p := by
    rw [hD] at hp
    rcases hp with h | h
    · exact ⟨(eII.1 h).trans (eΩ h).symm, (eII.2.1 h).trans (er h).symm,
        (eII.2.2 h).trans (eφ h).symm⟩
    · rcases p with ⟨u,v⟩
      obtain rfl := h.2.2
      have hExt : (u,0) ∈ regionExt uIn V0 := ⟨h.1,h.2.1,le_rfl,hV0.le⟩
      have hz := hzero u ⟨h.1,h.2.1⟩
      exact ⟨(eE.1 hExt).trans hz.1,(eE.2.1 hExt).trans hz.2.1,(eE.2.2 hExt).trans hz.2.2⟩
  refine ⟨ΩBG,rBG,φBG,Ω,r,φ,ΩV,rV,φV,ΩE,rE,φE,B,hSOL.1,eII,
    ⟨ePaperLapse,eI⟩,eE,hD,
    ⟨fun _ hp => (ePast _ hp).1,fun _ hp => (ePast _ hp).2.1,fun _ hp => (ePast _ hp).2.2⟩,?_⟩
  intro u1 hu1
  obtain ⟨B₁,hD₁,hLapse,hRadius,hScalar⟩ := covRestrictCone hn hΛ hu1 B hD
  obtain ⟨h31',h41'⟩ := covRestrictInterior hn hΛ hu1 hP1 h31 h41
  have hExt := covRestrictExterior (n := n) (κ := κ) (C_E := CE) hu1 hV0 hr0
    ⟨hse', fun p hp => by rcases p with ⟨u,v⟩; obtain rfl := hp.2.2; exact (hzero u ⟨hp.1,hp.2.1⟩).1,
      fun p hp => by rcases p with ⟨u,v⟩; obtain rfl := hp.2.2; exact (hzero u ⟨hp.1,hp.2.1⟩).2.1,
      fun p hp => by rcases p with ⟨u,v⟩; obtain rfl := hp.2.2; exact (hzero u ⟨hp.1,hp.2.1⟩).2.2,
      by rw [hDE]; simpa only [sub_neg_eq_add, neg_div, Nat.reduceAdd] using hrows⟩
  have hSub : b0P n u1 V0 ⊆ b0P n uIn V0 := B0.b0P_restrict hu1.1 V0 ▸ inter_subset_left
  have hRestricted := Model2.isDoubleNullSolution_mono hSOL.1 hSub (uniqueDiffOn_b0P hn hV0)
  refine ⟨B₁,hRestricted,h31',h41',?_,⟨hD₁,hLapse,hRadius,hScalar⟩,hIrows u1 hu1,hIIrows u1 hu1,?_⟩
  · rw [hLapse,hRadius,hScalar]
    exact hExt
  · intro D q γ p hp
    have hu : p.1 < 0 := by obtain ⟨x,hx,rfl⟩ := hp; exact hx.2.1
    have hx : 0 < |p.1| ^ q := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
    let S := |p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-q)
    have hS : 0 < S := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mpr hu.ne).ne') (by positivity)
    have hm : |p.1| ^ (q + 2) + |p.2| ^ (2 * (n : ℝ) - 1) = |p.1| ^ q * S := by
      dsimp [S]
      rw [Real.rpow_add (abs_pos.mpr hu.ne), Real.rpow_two, Real.rpow_neg (abs_nonneg p.1)]
      field_simp [hx.ne']
    obtain ⟨_,_,h3,h4,h5,h6,_⟩ := h41'.2.2.2.2.2.1 p hp
    change CI⁻¹ * (|p.1| ^ (q + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV D rV p at h3
    change partialV D rV p ≤ CI * (|p.1| ^ (q + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) at h4
    rw [hm] at h3 h4
    exact covInteriorRatio hCI hx hS ⟨h5,h6⟩ ⟨h3,h4⟩

end CriticalCollapse.FrontierCut
