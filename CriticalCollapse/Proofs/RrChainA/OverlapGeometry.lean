module

public import CriticalCollapse.Proofs.Ria279.OwnerGeometrySeven
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction
public import CriticalCollapse.Proofs.Phia285.TraceExport

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Ri211 Riabc272 Ria279

/-- Graph node RR-65-1 (P63-65-RERUNS L410–415), Region I supplier:
the actual outgoing radius derivative and quotient lapse have uniform
two-sided bounds on the original side of the matching curve. The common
cutoff precedes both signs of c, the cone and the solution fields. -/
theorem rr651_originalRegionWeights (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C ≥ (1 : ℝ), ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ p ∈ regionI c Λ uIn,
        (1/4 ≤ partialV (regionI c Λ uIn) r p ∧
          partialV (regionI c Λ uIn) r p ≤ 3/4) ∧
        (C⁻¹*(|p.1|/|p.2|)^(c^2) ≤ Ω p/partialV (regionI c Λ uIn) r p ∧
          Ω p/partialV (regionI c Λ uIn) r p ≤ C*(|p.1|/|p.2|)^(c^2)) := by
  let q : ℝ := (2*(n : ℝ)-1)/(2*n)
  let K : ℝ := (4 : ℝ)^(-2-1/(2*q))*|Λ|^(1/q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 3/4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  let C := 32*Real.exp (1/2 : ℝ)
  have hexp : 1 ≤ Real.exp (1/2 : ℝ) := Real.one_le_exp (by norm_num)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨bootstrapThreshold Λ q K,riaBc_threshold_positive hΛ hq hq1 hK,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ hs hdata p hp
  have hc0 : 3/4 ≤ c^2 := hc ▸ hq
  have hc1 : c^2 < 1 := hc ▸ hq1
  have hreg : regionI c Λ uIn = regionK (c^2) K uIn := by
    rw [regionI_eq_regionK (by linarith : 0 < c^2)]
    simp only [K,zC,hc,q]
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [hc,abs_of_neg huIn.2]
    linarith [huIn.1]
  rw [hreg] at hs hdata hp ⊢
  have hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    exact lt_of_le_of_ne (hdata.1 p hp).1
      (fun he => hlt.ne ((hdata.1 p hp).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t := by
    intro t ht
    have H := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩
  have hR := riaBc_global_radius_errors hΛ hc0 hc1 hK huIn.2 hcut hs hpos hcentre p hp
  have hG := riaBc_global_comparisons hΛ hc0 hc1 hK huIn.2 hcut hs hpos hcentre p hp
  have h4 : (1/16 : ℝ) ≤ (4 : ℝ)^(-2*c^2) := by
    have H := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (show (-2 : ℝ) ≤ -2*c^2 by linarith)
    norm_num at H ⊢
    exact H
  have hlo : C⁻¹ ≤ Real.exp (-(1/2 : ℝ))*2*(4 : ℝ)^(-2*c^2) := by
    rw [Real.exp_neg]
    dsimp [C]
    have he := Real.exp_pos (1/2 : ℝ)
    have H := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (Real.exp (1/2 : ℝ))⁻¹*2 by positivity)
    have hi : (32*Real.exp (1/2 : ℝ))⁻¹ ≤ (Real.exp (1/2 : ℝ))⁻¹*2*(1/16) := by
      field_simp
      norm_num
    exact hi.trans H
  have hhi : 2*Real.exp (1/2 : ℝ) ≤ C := by dsimp [C]; linarith [Real.exp_pos (1/2 : ℝ)]
  have hw : 0 ≤ (|p.1|/|p.2|)^(c^2) := Real.rpow_nonneg (by positivity) _
  exact ⟨⟨hR.1,hR.2.1⟩,
    (mul_le_mul_of_nonneg_right hlo hw).trans hG.2.1,
    hG.2.2.1.trans (mul_le_mul_of_nonneg_right hhi hw)⟩

end CriticalCollapse.RrChainA
