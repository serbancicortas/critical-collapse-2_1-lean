module

public import CriticalCollapse.Proofs.RrChainD.JUniformDerivation
public import CriticalCollapse.Proofs.RrChainD.CompactJets

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem Rrx294

/-- Analytic family closure supporting STRIP2-J (STRIP2J-CLOSE section 1.4):
derive J-Q, J-U and J-K from zeroth-order coefficients and raw edge jets,
with all G and J transports internal. Both coefficients and the cone
cutoff precede the cone, fields, epsilon and compact interval. The strict
per-cone epsilon cutoff and both source T losses are retained. Source
construction and source data realization remain obligations; this is
not an unconditional graph export. -/
theorem strip2J_uniformAnalyticFamily {n : ℕ} {c Λ K C epsB : ℝ}
    (hn : 4 ≤ n) (hc : (7/8 : ℝ) ≤ c^2) (hK : 1 ≤ K) (hC : 1 ≤ C) :
    ∃ R > 0, R ≤ 1 ∧ ∃ H ≥ (1 : ℝ), ∃ H1 > 0,
    ∀ uIn : ℝ, -R ≤ uIn → uIn < 0 →
    ∀ {wEnd : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
      (∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        uIn < (uEps eps) ∧
        (wEnd eps) < 0 ∧
        |(wEnd eps)| ≤ 1 ∧
        IsDoubleNullSolution 3 Λ (strip2 uIn (uEps eps) (wEnd eps)) (Ω eps) (r eps) (φ eps) ∧
        |(wEnd eps)| ≤ K*|(uEps eps)|^((c^2+2)/(2*(n : ℝ))) ∧
        |(wEnd eps)|^((n : ℝ)/(c^2+2)) ≤ K*|(uEps eps)|^((1 : ℝ)/2) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (wEnd eps), |p.1| ≤ C*(r eps) p) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (wEnd eps), (r eps) p ≤ C*|p.1|) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (wEnd eps), |partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p| ≤ C) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (wEnd eps), C⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (wEnd eps), partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1))) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (wEnd eps), C⁻¹*|p.1|^c^2 ≤ (Ω eps) p) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (wEnd eps), (Ω eps) p ≤ C*|p.1|^c^2) ∧
        (∀ w ∈ Icc (wEnd eps) 0, |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) ((uEps eps),w)| ≤ C*(|(uEps eps)|^(c^2+1)+|w|^((n : ℝ)-1)*|(uEps eps)|^(-(1 : ℝ)/2))) ∧
        (∀ w ∈ Icc (wEnd eps) 0, |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) ((uEps eps),w)| ≤ C*(|(uEps eps)|^(2*c^2+2)+|w|^((n : ℝ)-2)*|(uEps eps)|^(-(1 : ℝ)/2))) ∧
        (∀ w ∈ Icc (wEnd eps) 0, |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) ((uEps eps),w)| ≤ C*(|(uEps eps)|^(3*c^2+3)+|w|^((n : ℝ)-3)*|(uEps eps)|^(-(1 : ℝ)/2)+|w|^((n : ℝ)-2-(n : ℝ)/(c^2+2))*|(uEps eps)|^(c^2+1))) ∧
        (∀ w ∈ Icc (wEnd eps) 0, |partialV (strip2 uIn (uEps eps) (wEnd eps)) (fun q => Real.log ((Ω eps) q)) ((uEps eps),w)| ≤ C*(|(uEps eps)|^(c^2+1)+|w|^((n : ℝ)-1-(n : ℝ)/(c^2+2)))) ∧
        (∀ w ∈ Icc (wEnd eps) 0, |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (fun q => Real.log ((Ω eps) q))) ((uEps eps),w)| ≤ C*(|(uEps eps)|^(2*c^2+2)+|w|^((n : ℝ)-2-(n : ℝ)/(c^2+2)))) ∧
        (∀ u ∈ Icc uIn (uEps eps),
        |partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) (u,(wEnd eps))| ≤ C*|u|^(-1 : ℝ)) ∧
        (∀ w ∈ Icc (wEnd eps) 0,
        |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (fun q => Real.log ((Ω eps) q)))) ((uEps eps),w)| ≤
          C*|(uEps eps)|^(-(1/(4*(n : ℝ)-2)))*(|(uEps eps)|^(3*c^2+3)+|w|^((n : ℝ)-2-(n : ℝ)/(c^2+2))+|w|^((n : ℝ)-3)*|(uEps eps)|^(-(1 : ℝ)/2)))) →
      (∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Ω eps) q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
      ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
      ∀ p ∈ strip2 uIn (uEps eps) (wEnd eps),
        |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (fun q => Real.log ((Ω eps) q)))) p| ≤
          H*|(uEps eps)|^(-(1/(4*(n : ℝ)-2)))*(|p.1|^(3*c^2+3)+|p.2|^((n : ℝ)-2-(n : ℝ)/(c^2+2))+|p.2|^((n : ℝ)-3)*|(uEps eps)|^(-(1 : ℝ)/2)) ∧
        |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤
          H*|(uEps eps)|^(-(1/(4*(n : ℝ)-2)))*(|p.1|^(4*c^2+5)+|p.1|^(c^2+2)*|p.2|^((n : ℝ)-2-(n : ℝ)/(c^2+2))+|p.2|^((n : ℝ)-3)+
            (|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1))*|p.2|^((n : ℝ)-3)*|(uEps eps)|^(-(1 : ℝ)/2))) ∧
      ∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        ∀ eps ∈ Icc epsA epsZ, ∀ p ∈ strip2 uIn (uEps eps) (wEnd eps),
          |partialV (strip2 uIn (uEps eps) (wEnd eps))
            (partialV (strip2 uIn (uEps eps) (wEnd eps))
              (partialV (strip2 uIn (uEps eps) (wEnd eps))
                (fun q => Real.log (Ω eps q)))) p| +
          |partialV (strip2 uIn (uEps eps) (wEnd eps))
            (partialV (strip2 uIn (uEps eps) (wEnd eps))
              (partialV (strip2 uIn (uEps eps) (wEnd eps))
                (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤
            H1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ∧
          H1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ≤
            H1 * (2 : ℝ) ^ (4 / (7 * epsA)) := by
  have ha : (3 : ℝ)/4 ≤ c^2 := by linarith only [hc]
  have hm : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ (1 : ℝ)/(4*(n : ℝ)-2) :=
    div_nonneg zero_le_one (by linarith only [hm])
  obtain ⟨R,hR,hR1,H,hH,hRows⟩ := strip2J_uniformAnalyticClosure
    (Λ := Λ) ha hm hK hC hd
  refine ⟨R,hR,hR1,H,hH,8*H,by positivity,?_⟩
  intro uIn hu0 hu1 wEnd Ω r φ hData
  have hCone : |uIn| ≤ R := by rw [abs_of_neg hu1]; linarith only [hu0]
  have JU : ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Ω eps) q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
      ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
      ∀ p ∈ strip2 uIn (uEps eps) (wEnd eps),
        |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (fun q => Real.log ((Ω eps) q)))) p| ≤
          H*|(uEps eps)|^(-(1/(4*(n : ℝ)-2)))*(|p.1|^(3*c^2+3)+|p.2|^((n : ℝ)-2-(n : ℝ)/(c^2+2))+|p.2|^((n : ℝ)-3)*|(uEps eps)|^(-(1 : ℝ)/2)) ∧
        |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤
          H*|(uEps eps)|^(-(1/(4*(n : ℝ)-2)))*(|p.1|^(4*c^2+5)+|p.1|^(c^2+2)*|p.2|^((n : ℝ)-2-(n : ℝ)/(c^2+2))+|p.2|^((n : ℝ)-3)+
            (|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1))*|p.2|^((n : ℝ)-3)*|(uEps eps)|^(-(1 : ℝ)/2)) := by
    intro eps he0 heB he1
    obtain ⟨hu,hw,hW,hsol,hwidth,hwidthPower,hRadius,hrsize,hRu,hRvLo,hRvHi,
      hOmegaLo,hOmegaHi,hData1,hData2,hData3,hDataL1,hDataL2,hDataU,hDataL3⟩ :=
      hData eps he0 heB he1
    exact hRows hu (uEps_neg he0) hw hCone hW hsol hwidth hwidthPower
      hRadius hrsize hRu hRvLo hRvHi hOmegaLo hOmegaHi hData1 hData2 hData3
      hDataL1 hDataL2 hDataU hDataL3
  refine ⟨JU,?_⟩
  intro epsA epsZ heA heAZ heZ heZ1 eps he p hp
  have he0 : 0 < eps := heA.trans_le he.1
  have heB : eps ≤ epsB := he.2.trans heZ
  have he1 : eps < eps1 uIn := he.2.trans_lt heZ1
  obtain ⟨_,_,_,hJets⟩ := JU eps he0 heB he1
  have hpU : |p.1| ≤ 1 := by
    rw [abs_of_nonpos (hp.2.1.trans (uEps_neg he0).le)]
    linarith only [hp.1,hu0,hR1]
  have hpW : |p.2| ≤ 1 := by
    obtain ⟨_,hw,hW,_⟩ := hData eps he0 heB he1
    rw [abs_of_nonpos hp.2.2.2]
    rw [abs_of_neg hw] at hW
    linarith only [hp.2.2.1,hW]
  exact Rrx294.strip2J_compactBound_of_weighted hn hc heA he.1
    (abs_nonneg _) hpU (abs_nonneg _) hpW (by linarith only [hH])
    (by simpa only [neg_div] using (hJets p hp).1)
    (by simpa only [neg_div] using (hJets p hp).2)

end CriticalCollapse.RrChainD
