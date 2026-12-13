module

public import CriticalCollapse.Proofs.RrChainA.ClippedIncomingTransport
public import CriticalCollapse.Proofs.GarfProv.Solves
public import CriticalCollapse.Proofs.Rij276.WeightedWave

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Rij276

/-- R63B-4 K1f (RR-63B-STEPS L205): on the centre the first within-domain
derivatives of the scalar error vanish by centre normalization. -/
theorem r63b4_scalarErrorCentreJets {D : Set (ℝ × ℝ)} {k : ℕ} {c Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hd : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) (hc : p.1 = p.2) :
    partialU D (fun q => φ q-phi c q) p = 0 ∧
    partialV D (fun q => φ q-phi c q) p = 0 := by
  have hk : k ≠ 0 := by
    have := hs.1
    omega
  have hdφ := hs.2.2.2.2.1.differentiableOn (by exact_mod_cast hk)
  have hdG := (garfExact_smooth c).2.differentiableOn (by norm_num)
  have hu := Model2.partialU_subset hD0 hs.2.1 hp (hdG _ (hD0 hp))
  have hv := Model2.partialV_subset hD0 hs.2.1 hp (hdG _ (hD0 hp))
  have hG := (GarfProv.explicit_center c).2 p (hD0 hp) hc
  have hdc := hd.2 p hp hc
  constructor
  · rw [partialU_sub (hs.2.1 p hp) (hdφ p hp) ((hdG.mono hD0) p hp),hu,
      hdc.2.2.1,hG.2.2.1,sub_self]
  · rw [partialV_sub (hs.2.1 p hp) (hdφ p hp) ((hdG.mono hD0) p hp),hv,
      hdc.2.2.2.1,hG.2.2.2.1,sub_self]

/-- R63B-4 K1f (arXiv v1 L.1197–1199): the two weighted scalar estimates
give the unweighted estimates on the entire domain, including its centre. -/
theorem r63b4_scalarBackConversionOnRegion {D : Set (ℝ × ℝ)} {k : ℕ} {c Λ E M B : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hd : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hE : 0 ≤ E) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    let f := fun q => φ q-phi c q
    let δ := (1-c^2)*(3+2*c^2)/2
    let W := weightedScalar r φ c
    ∀ p ∈ D,
      let HU := |p.1|^δ
      let HV := |p.1| *(|p.1|/|p.2|)^(c^2)+HU
      |f p| ≤ E*(r p*HU) →
      |partialU D r p| ≤ M → |partialV D r p| ≤ M →
      |partialU D W p| ≤ B*Real.sqrt (r p)*HU →
      |partialV D W p| ≤ B*Real.sqrt (r p)*HV →
      |partialU D f p| ≤ (B+M*E/2)*HU ∧
      |partialV D f p| ≤ (B+M*E/2)*HV := by
  intro f δ W p hp HU HV hf hru hrv hU hV
  have hHU : 0 ≤ HU := by dsimp [HU]; positivity
  have hExtra : 0 ≤ |p.1| *(|p.1|/|p.2|)^(c^2) := by
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) _)
  have hUV : HU ≤ HV := by dsimp [HV]; linarith only [hExtra]
  rcases eq_or_lt_of_le (hD0 hp).1 with hEq | hLt
  · obtain ⟨hu,hv⟩ := r63b4_scalarErrorCentreJets hs hd hD0 hp hEq
    change partialU D f p = 0 at hu
    change partialV D f p = 0 at hv
    rw [hu,hv,abs_zero]
    have hCoeff : 0 ≤ B+M*E/2 := by positivity
    exact ⟨mul_nonneg hCoeff hHU,mul_nonneg hCoeff (hHU.trans hUV)⟩
  · have hR : 0 < r p :=
      lt_of_le_of_ne (hd.1 p hp).1 (fun hz => hLt.ne ((hd.1 p hp).2.mp hz.symm))
    have hk : 1 ≤ k := by have := hs.1; omega
    have hr : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by exact_mod_cast (hk.trans (Nat.le_succ k)))
    have hφ : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hk)
    have hG : ContDiffOn ℝ 1 (phi c) D := ((garfExact_smooth c).2.of_le (by norm_num)).mono hD0
    exact r63b4_scalarDerivativeBackConversion hp hs.2.1 hr (hφ.sub hG)
      hR hUV hE hM hf hru hrv hU hV

end CriticalCollapse.RrChainA
