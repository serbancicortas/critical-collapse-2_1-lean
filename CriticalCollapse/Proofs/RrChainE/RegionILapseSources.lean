module

public import CriticalCollapse.Proofs.RrChainE.RegionIActualConsumers

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set DoubleNull NCData Elem Rrx294 RrChainA Ri211 GammaCe

/-- RR-F1-RI, consumers I-1 and I-4 (RR-F1-DOWNSTREAM §2.1, step 3).
The first and second outgoing derivatives of the physical lapse have
the stated anomaly contributions in the radius and lapse equations.
The shared prefactor is the physical lapse evaluated at the same point.
The two logarithmic jets can be split even at a closed endpoint. -/
theorem rrF1RI_lapseSourceSplit {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ : ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (h₁ h₂ : ℝ) :
    let ℓ := partialV D (fun q => Real.log (Ω q)) p-h₁
    let ℓ₂ := partialV D (partialV D (fun q => Real.log (Ω q))) p-h₂
    partialV D Ω p-Ω p*ℓ = Ω p*h₁ ∧
    partialV D (partialV D Ω) p-Ω p*(ℓ₂+ℓ^2) =
      Ω p*(h₂+2*h₁*ℓ+h₁^2) := by
  intro ℓ ℓ₂
  let L := fun q => Real.log (Ω q)
  have hPos : ∀ q ∈ D, 0 < Ω q := hs.2.2.2.2.2.1
  have dΩ := hs.2.2.1.differentiableOn (by norm_num)
  have hL : ContDiffOn ℝ 2 L D :=
    (hs.2.2.1.of_le (by norm_num)).log (fun q hq => (hPos q hq).ne')
  have hFirst : EqOn (partialV D Ω) (fun q => Ω q*partialV D L q) D := by
    intro q hq
    dsimp only [L]
    rw [GT03.partialV_log (hs.2.1 q hq) (dΩ q hq) (hPos q hq).ne',
      ← mul_assoc,mul_inv_cancel₀ (hPos q hq).ne',one_mul]
  have hSecond : partialV D (partialV D Ω) p =
      Ω p*(partialV D (partialV D L) p+(partialV D L p)^2) := by
    rw [partialV_congr hFirst hp,
      partialV_mul (hs.2.1 p hp) (dΩ p hp)
        (differentiableWithinAt_partialV hL hs.2.1 hp),hFirst hp]
    ring
  constructor
  · rw [hFirst hp]
    change Ω p*partialV D L p-Ω p*(partialV D L p-h₁) = _
    ring
  · rw [hSecond]
    change Ω p*(partialV D (partialV D L) p+(partialV D L p)^2)-
      Ω p*(partialV D (partialV D L) p-h₂+(partialV D L p-h₁)^2) = _
    change _ = Ω p*(h₂+2*h₁*(partialV D L p-h₁)+h₁^2)
    ring

/-- RR-F1-RI, consumers I-1 and I-4 (RR-F1-DOWNSTREAM §2.1, step 3).
The physical lapse derivatives contribute errors in the two printed
crude weights. The positive lapse and the exact logarithmic jet split
suffice to pass from the anomaly coefficients to the source integrands. -/
theorem rrF1RI_lapseSources {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ a uEnd eps A C : ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (h₁ h₂ : ℝ) :
    let ℓ := partialV D (fun q => Real.log (Ω q)) p-h₁
    let ℓ₂ := partialV D (partialV D (fun q => Real.log (Ω q))) p-h₂
    let Q := (|p.1|/|p.2|)^a
    let F := eps*|uEnd|^(2-a*(a+1))
    Ω p ≤ A*Q →
    |h₁| ≤ C*F*|p.2|⁻¹ →
    |h₂+2*h₁*ℓ+h₁^2| ≤ C*F*|p.2|^(-2 : ℝ) →
    |partialV D Ω p-Ω p*ℓ| ≤ A*C*F*(Q*|p.2|⁻¹) ∧
    |partialV D (partialV D Ω) p-Ω p*(ℓ₂+ℓ^2)| ≤
      A*C*F*(Q*|p.2|^(-2 : ℝ)) := by
  intro ℓ ℓ₂ Q F hΩ h₁bound h₂bound
  obtain ⟨h₁split,h₂split⟩ := rrF1RI_lapseSourceSplit hs hp h₁ h₂
  have hPos := hs.2.2.2.2.2.1 p hp
  constructor
  · rw [h₁split,abs_mul,abs_of_pos hPos]
    calc
      _ ≤ (A*Q)*(C*F*|p.2|⁻¹) :=
        mul_le_mul hΩ h₁bound (abs_nonneg _) (hPos.le.trans hΩ)
      _ = _ := by ring
  · rw [h₂split,abs_mul,abs_of_pos hPos]
    calc
      _ ≤ (A*Q)*(C*F*|p.2|^(-2 : ℝ)) :=
        mul_le_mul hΩ h₂bound (abs_nonneg _) (hPos.le.trans hΩ)
      _ = _ := by ring

/-- RR-F1-RI, consumers I-1, I-2 and I-4 (RR-F1-DOWNSTREAM §§2.1–2.2).
On the prescribed epsilon family, the signed anomaly contributes in the
printed physical lapse and radius source weights. The constants precede
the cone and epsilon. The source crude lapse and radius rows suffice for
this local comparison. -/
theorem rrF1RI_actualLapseAndRadiusSources {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ U > 0, U ≤ 1 ∧ ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ c uIn eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn < 0 → |uIn| ≤ U → 0 < eps → eps ≤ 1/16 →
      ∀ D : NonCollapsingSolutionData (uEps eps) (vCurveEps c Λ eps (uEps eps)) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = regionIEps uIn (uEps eps) c Λ eps →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      ∀ p ∈ D.domainEps,
      let a := uEps eps
      let b₁ := partialV D.domain D.radius (a,p.2)
      let b₂ := partialV D.domain (partialV D.domain D.radius) (a,p.2)
      let b₃ := partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,p.2)
      let h₁ := if a < p.2 then eps*(2-eps)*(b₂/b₁) else 0
      let h₂ := if a < p.2 then eps*(2-eps)*(b₃/b₁-(b₂/b₁)^2) else 0
      let ℓ := partialV D.domainEps (fun q => Real.log (D.OmegaEpsSq q)) p-h₁
      let rv := partialV D.domainEps D.radiusEps p
      let rvv := partialV D.domainEps (partialV D.domainEps D.radiusEps) p
      |ℓ| ≤ B*|p.2|⁻¹ → D.radiusEps p ≤ |p.1| →
      |rv| ≤ B → |rvv| ≤ B*D.radiusEps p*(|p.1|/|p.2|)^((cEps c eps)^2+1) →
      let Ω := D.OmegaEpsSq
      let G := D.domainEps
      let ℓ₂ := partialV G (partialV G (fun q => Real.log (Ω q))) p-h₂
      let Q := (|p.1|/|p.2|)^(c^2)
      let F := eps*|a|^(2-c^2*(c^2+1))
      Ω p ≤ A*Q →
      |partialV G Ω p-Ω p*ℓ| ≤ C₁*F*(Q*|p.2|⁻¹) ∧
      |partialV G (partialV G Ω) p-Ω p*(ℓ₂+ℓ^2)| ≤ C₁*F*(Q*|p.2|^(-2 : ℝ)) ∧
      |rv*h₂+rvv*h₁| ≤ C₂*eps*|p.1|^((cEps c eps)^2+2)*|p.2|^((-(cEps c eps)^2-2) : ℝ) := by
  obtain ⟨U,hU,hU1,C₁,hC₁,C₂,hC₂,H⟩ := rrF1RI_actualConsumerWeights hn hΛ hB
  refine ⟨U,hU,hU1,A*C₁,mul_pos hA hC₁,C₂,hC₂,?_⟩
  intro c uIn eps hc huIn huCut he he16 D hdom hdomE hCenter p hp
    a b₁ b₂ b₃ h₁ h₂ ℓ rv rvv hℓ hr hrv hrvv Ω G ℓ₂ Q F hΩ
  obtain ⟨h₁bound,h₂bound,hRadius⟩ :=
    H c uIn eps hc huIn huCut he he16 D hdom hdomE hCenter p hp hℓ hr hrv hrvv
  obtain ⟨h₁source,h₂source⟩ :=
    rrF1RI_lapseSources (a := c^2) (uEnd := a) (eps := eps) (C := C₁)
      D.solutionEps hp h₁ h₂ hΩ
      (by
        change |h₁| ≤ C₁*eps*|a|^(2-c^2*(c^2+1))*|p.2|⁻¹ at h₁bound
        simpa only [mul_assoc] using h₁bound)
      (by
        change |h₂+2*h₁*ℓ+h₁^2| ≤ C₁*eps*|a|^(2-c^2*(c^2+1))*|p.2|^(-2 : ℝ)
          at h₂bound
        simpa only [mul_assoc] using h₂bound)
  exact ⟨h₁source,h₂source,hRadius⟩

end CriticalCollapse.RrChainE
