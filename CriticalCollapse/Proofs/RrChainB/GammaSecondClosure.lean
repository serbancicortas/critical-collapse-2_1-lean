module

public import CriticalCollapse.Proofs.RrChainB.GammaSecondBound
public import CriticalCollapse.Proofs.RrChainB.LogDifferenceJets
public import CriticalCollapse.Proofs.RrChainB.BackgroundLogGamma

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4, L.519–528):
complete quantitative conversion from the uniform source log majorants
to the printed second-gamma weight. The output constant is fixed before
theta, epsilon, coordinates, domain and fields. All three background
gamma jets and both relative-log jets are derived, and the square term
is retained. The full preceding estimates are still needed to supply the displayed
analytic hypotheses. -/
theorem rr63Dc2E2_uniformGammaClosure (BG BL BX BE CE M : ℝ) (hBG : 0 ≤ BG) :
    ∃ C > 0, ∀ theta eps X V s : ℝ,
    0 < theta → theta ≤ 1 → eps ∈ Icc (0 : ℝ) 1 → 1 ≤ X → 0 < V →
    ∀ (D : Set (ℝ × ℝ)) (g ge : ℝ × ℝ → ℝ),
    UniqueDiffOn ℝ D → ContDiffOn ℝ 2 g D → ContDiffOn ℝ 2 ge D →
    (∀ q ∈ D, 0 < g q) → (∀ q ∈ D, 0 < ge q) →
    ∀ p ∈ D,
    |g p| ≤ BG*X^s →
    |partialV D (fun q => Real.log (g q)) p| ≤ BL/V →
    |partialV D (partialV D (fun q => Real.log (g q))) p| ≤ BL/V^2 →
    |Real.log (ge p)-Real.log (g p)| ≤ BX*eps*(1+Real.log X) →
    |Real.log (ge p)-Real.log (g p)| ≤ M →
    |partialV D (logarithmicGammaDifference g ge eps) p| ≤ BE*eps/V →
    |partialV D (partialV D (logarithmicGammaDifference g ge eps)) p| ≤
      CE*eps*theta⁻¹^3/V^2*X^(2*theta) →
    |partialV D (partialV D (fun q => ge q-g q)) p| ≤
      C*eps*theta⁻¹^3/V^2*X^(s+4*theta) := by
  let BC := max 0 (max BG (max (BG*BL) (max (BG*(BL+BL^2))
    (max BX (max (BE+2*BL) (CE+2*BL))))))
  have hBC : 0 ≤ BC := le_max_left _ _
  have hBGc : BG ≤ BC := by simp [BC,le_max_iff]
  have hBG1c : BG*BL ≤ BC := by simp [BC,le_max_iff]
  have hBG2c : BG*(BL+BL^2) ≤ BC := by simp [BC,le_max_iff]
  have hBXc : BX ≤ BC := by simp [BC,le_max_iff]
  have hBEc : BE+2*BL ≤ BC := by simp [BC,le_max_iff]
  have hCEc : CE+2*BL ≤ BC := by simp [BC,le_max_iff]
  let C := 1+(4+BC)*BC^2*Real.exp M
  have hC : 0 < C := by dsimp [C]; positivity
  have hcoef : (4+BC)*BC^2*Real.exp M ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro theta eps X V s ht ht1 heps hX hV D g ge hD hG hGE hg he p hp
    hgamma hlog1 hlog2 hXi hXiM hell1 hell2
  have he0 : 0 ≤ eps := heps.1
  have he1 : eps ≤ 1 := heps.2
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hS : 0 ≤ X^s := Real.rpow_nonneg hx.le _
  have hQ : 1 ≤ X^theta := Real.one_le_rpow hX ht.le
  have hK : 1 ≤ theta⁻¹ := (one_le_inv₀ ht).mpr ht1
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hBL : 0 ≤ BL := by
    have hh : 0 ≤ BL/V := (abs_nonneg _).trans hlog1
    have hm := mul_nonneg hh hV.le
    rwa [div_mul_cancel₀ BL hV.ne'] at hm
  have hscale : |eps*(2-eps)| ≤ 2*eps := by
    rw [abs_of_nonneg (mul_nonneg heps.1 (by linarith only [heps.2]))]
    nlinarith only [sq_nonneg eps]
  have hXi1 : |partialV D (fun q => Real.log (ge q)-Real.log (g q)) p| ≤
      (BE+2*BL)*eps/V := by
    rw [(rr63Dc2E2_relativeLogJets (eps := eps) hD hG hGE hg he hp).1]
    calc
      _ ≤ |partialV D (logarithmicGammaDifference g ge eps) p|+
          |eps*(2-eps)*partialV D (fun q => Real.log (g q)) p| := abs_sub _ _
      _ ≤ BE*eps/V+(2*eps)*(BL/V) := by rw [abs_mul]; gcongr
      _ = _ := by ring
  have hpow : X^(2*theta) = (X^theta)^2 := by
    rw [show 2*theta = theta*2 by ring,Real.rpow_mul hx.le,Real.rpow_two]
  have hXi2 : |partialV D (partialV D (fun q => Real.log (ge q)-Real.log (g q))) p| ≤
      (CE+2*BL)*eps*theta⁻¹^3/V^2*X^(2*theta) := by
    rw [hpow] at hell2 ⊢
    exact rr63Dc2E2_relativeLogSecondBound hD hG hGE hg he hp hK hQ hV
      hBL heps.1 heps.2 hell2 hlog2
  obtain ⟨hg1,hg2⟩ := rr63Dc2E2_gammaJetsOfLog hD hG hg hp hBG hS hgamma hlog1 hlog2
  have H := rr63Dc2E2_secondGammaBound hD hG hGE hg he hp hX hV ht ht1
    heps.1 heps.2 hBC
    (hgamma.trans (by gcongr)) (hg1.trans (by gcongr)) (hg2.trans (by gcongr))
    (hXi.trans (by gcongr)) hXiM (hXi1.trans (by gcongr)) (hXi2.trans (by gcongr))
  apply H.trans
  calc
    _ ≤ C*eps*theta⁻¹^3/V^2*X^(s+2*theta) := by gcongr
    _ ≤ C*eps*theta⁻¹^3/V^2*X^(s+4*theta) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [ht])) (by positivity)

end CriticalCollapse.RrChainB
