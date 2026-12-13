module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionITransport
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.WeightedNull
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.LossWeights
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ExactEpsilonConversion
public import CriticalCollapse.Proofs.RiEps.BondiC3Regularity

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set DoubleNull B0 B0x287 NCData GammaCe Cond
open scoped Function

/-- Graph node P:region-i-epsilon-proposition (L2536–2556).
The frozen radial estimates and equal-radius convergence hold in the
literal background and perturbed Bondi charts of the parent interface. -/
theorem regionI_bondiOnFrozen
    {n : ℕ} {c Λ uIn ε η CF C C_in : ℝ}
    (hΛ : Λ < 0) (hε : 0 < ε) (hcε : cEps c ε ≠ 0)
    (hCF : 0 < CF) (hFC : CF ≤ C) (hFC₂ : CF^2 ≤ C)
    {Ω2 r φ Ω2ε rε φε : ℝ × ℝ → ℝ} :
    let uEps := Elem.uEps ε
    let cε := cEps c ε
    let cεSq := cε^2
    let α := alphaC c
    let N : ℝ := n
    let D_bg := b0D uIn
    let RIε := regionIEps uIn uEps c Λ ε
    RIε ⊆ D_bg →
    IsDoubleNullSolution 3 Λ RIε Ω2ε rε φε →
    IsDoubleNullSolution 3 Λ D_bg Ω2 r φ →
    (∀ p ∈ D_bg, 0 < partialV D_bg r p) →
    (∀ p ∈ D_bg, 0 ≤ r p) →
    (∀ p ∈ RIε, (1/4 : ℝ) ≤ partialV RIε rε p) →
    FrozenRegionIWeightedNull c Λ uIn ε CF Ω2ε rε φε →
    (∀ p ∈ RIε,
        let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
        let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
        |bondiDr1 RIε rε γε p| ≤ CF * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-1 : ℝ)) ∧
        |bondiDr2 RIε rε γε p| ≤ CF * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-2 : ℝ)) ∧
        |bondiDr3 RIε rε γε p| ≤ CF * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-3 : ℝ)) ∧
        |γBarε p| ≤ CF ∧
        |bondiDr1 RIε rε γBarε p| ≤ CF * (rε p * |p.1 / p.2| ^ (cε ^ 2)) ∧
        |bondiDr2 RIε rε γBarε p| ≤
          CF * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-1 : ℝ)) ∧
        |bondiDr3 RIε rε γBarε p| ≤
          CF * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-2 : ℝ)) ∧
        |bondiDr1 RIε rε φε p| ≤ CF * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
        |bondiDr2 RIε rε φε p| ≤
          CF * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
        |bondiDr3 RIε rε φε p| ≤
          CF * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ)) ∧
        |partialU RIε φε p| ≤ CF * |p.1| ^ (-1 : ℝ) ∧
        |bondiDr1 RIε rε (partialU RIε φε) p| ≤
          CF * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (-(1 / 2) : ℝ)) ∧
        |bondiDr2 RIε rε (partialU RIε φε) p| ≤ CF * |p.1 * p.2| ^ (-(3 / 2) : ℝ)) →
    (∀ v : ℝ, (uIn, v) ∈ RIε →
        |φε (uIn, v)| ≤ C_in ∧ |bondiDr1 RIε rε φε (uIn, v)| ≤ C_in ∧
        |bondiDr2 RIε rε φε (uIn, v)| ≤ C_in ∧ |bondiDr3 RIε rε φε (uIn, v)| ≤ C_in) →
    (∀ p ∈ RIε,
        let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
        let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
        let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
        let γBar_bg : ℝ × ℝ → ℝ := lapseGammaBar D_bg r
        |γε p - γ_bg p| ≤ CF * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
        |bondiDr1 RIε rε γε p - bondiDr1 D_bg r γ_bg p| ≤
          CF * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
        |bondiDr2 RIε rε γε p - bondiDr2 D_bg r γ_bg p| ≤
          CF * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
        |γBarε p - γBar_bg p| ≤ CF * (ε * r p * |p.1| ^ (1 - η / (10 * N))) ∧
        |bondiDr1 RIε rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
          CF * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
        |bondiDr2 RIε rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
          CF * (ε * |p.1 / p.2| ^ (c ^ 2 + 1 + η / (10 * N))) ∧
        |bondiDr1 RIε rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
          CF * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
        |bondiDr2 RIε rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
          CF * (ε * r p * |p.2| ^ (-1 : ℝ) *
            |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
        |partialU RIε φε p - (1 - ε) * partialU D_bg φ p| ≤
          CF * (ε * |p.1| ^ (1 + α / (2 * c ^ 2) - α - η / (10 * N))) ∧
        |bondiDr1 RIε rε (partialU RIε φε) p -
            (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
          CF * (ε * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)))) →
    (∀ v : ℝ, (uIn, v) ∈ RIε → ∃ v' : ℝ, (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) →
    (∀ v v' : ℝ, (uIn, v) ∈ RIε → (uIn, v') ∈ D_bg → rε (uIn, v) = r (uIn, v') →
        |φε (uIn, v) - φ (uIn, v')| ≤ C_in * ε ∧
        |bondiDr1 RIε rε φε (uIn, v) - bondiDr1 D_bg r φ (uIn, v')| ≤ C_in * ε ∧
        |bondiDr2 RIε rε φε (uIn, v) - bondiDr2 D_bg r φ (uIn, v')| ≤ C_in * ε) →
    let D := RIε
    let DB := D_bg
    let γ := Model2.renormLapse DB Ω2 r
    let γε := Model2.renormLapse D Ω2ε rε
    let loss := η / (10 * (n : ℝ))
    let γbar := Gt36.bondiGammabar DB r
    let γbarε := Gt36.bondiGammabar D rε
    let chart := Gt36.bondiMap r
    let chartε := Gt36.bondiMap rε
    let B := chart '' DB
    let Bε := chartε '' D
    let inv := Function.invFunOn chart DB
    let invε := Function.invFunOn chartε D
    let f := φ ∘ inv
    let fε := φε ∘ invε
    let g := γ ∘ inv
    let gε := γε ∘ invε
    let h := γbar ∘ inv
    let hε := γbarε ∘ invε
    let N := fun q => BondiConv2.bondiN B (h q) f q
    let Nε := fun q => BondiConv2.bondiN Bε (hε q) fε q
    (∀ a ∈ ({fε, gε, hε} : Set (ℝ × ℝ → ℝ)), ContDiffOn ℝ 3 a Bε) ∧
    (∀ p ∈ D,
      let q := chart p
      let qε := chartε p
      let r := r p
      let u := |p.1|
      let v := |p.2|
      let X := |p.1 / p.2|
      let w := X^(cεSq)
      (∀ a ∈ ({φε, γε, γbarε} : Set (ℝ × ℝ → ℝ)),
        let A := a ∘ invε
        let r₁ := partialV D rε p
        let r₂ := partialV D (partialV D rε) p
        let r₃ := partialV D (partialV D (partialV D rε)) p
        let a₁ := partialV D a p
        let a₂ := partialV D (partialV D a) p
        let a₃ := partialV D (partialV D (partialV D a)) p
        A qε = a p ∧
        partialV Bε A qε = a₁ / r₁ ∧
        ((partialV Bε)^[2] A) qε = a₂ / r₁^2 - r₂ * a₁ / r₁^3 ∧
        ((partialV Bε)^[3] A) qε =
          a₃ / r₁^3 - 3 * r₂ * a₂ / r₁^4 - r₃ * a₁ / r₁^4 + 3 * r₂^2 * a₁ / r₁^5 ∧
        |partialV Bε A qε| ≤ 4 * |a₁| ∧
        |((partialV Bε)^[2] A) qε| ≤ 16 * |a₂| + 64 * |r₂| * |a₁| ∧
        |((partialV Bε)^[3] A) qε| ≤
          64 * |a₃| + 768 * |r₂| * |a₂| + 256 * |r₃| * |a₁| + 3072 * |r₂|^2 * |a₁|) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |((partialV Bε)^[k] fε) qε| ≤ C / (Real.sqrt u * Real.sqrt v * v^(k - 1)) ∧
        |((partialV Bε)^[k] gε) qε| ≤ C * w / v^k ∧
        |((partialV Bε)^[k] hε) qε| ≤ C * w * u / v^(k - 1)) ∧
      Nε qε = partialU D φε p ∧
      partialV Bε Nε qε =
        partialV D (partialU D φε) p / partialV D rε p ∧
      ((partialV Bε)^[2] Nε) qε =
        partialV D (partialV D (partialU D φε)) p / (partialV D rε p)^2 -
          partialV D (partialV D rε) p * partialV D (partialU D φε) p /
            (partialV D rε p)^3 ∧
      |gε qε| ≤ C * w ∧
      |hε qε| ≤ C ∧
      |Nε qε| ≤ C / u ∧
      |partialV Bε Nε qε| ≤ C / u^2 * X^(1 / 2 : ℝ) ∧
      |((partialV Bε)^[2] Nε) qε| ≤ C / u^3 * X^(3 / 2 : ℝ) ∧
      (∀ i : ℕ, i ≤ 2 →
        |((partialV Bε)^[i] gε) qε - ((partialV B)^[i] g) q| ≤
          C * ε * v^(-(i : ℝ)) * X^(c^2 + loss)) ∧
      |hε qε - h q| ≤ C * ε * r * u^(1 - loss) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        |((partialV Bε)^[j] hε) qε - ((partialV B)^[j] h) q| ≤
          C * ε * r^(2 - j) * X^(c^2 + (j : ℝ) - 1 + loss) ∧
        |((partialV Bε)^[j] fε) qε - (1 - ε) * ((partialV B)^[j] f) q| ≤
          C * ε * r * v^(1 - (j : ℝ)) * X^(c^2 + (1 / 2 : ℝ) + loss)) ∧
      |Nε qε - (1 - ε) * N q| ≤ C * ε * u^(1 + α / (2 * c^2) - α - loss) ∧
      |partialV Bε Nε qε - (1 - ε) * partialV B N q| ≤
        C * ε * X^(c^2 + (1 / 2 : ℝ) + loss)) ∧
    (∀ ρ : ℝ, (uIn, ρ) ∈ Bε → ∀ k : ℕ, k ≤ 3 →
      |((partialV Bε)^[k] fε) (uIn, ρ)| ≤ C_in) ∧
    ∀ ρ : ℝ, (uIn, ρ) ∈ Bε → (uIn, ρ) ∈ B ∧
      ∀ i : ℕ, i ≤ 2 →
        |((partialV Bε)^[i] fε) (uIn, ρ) - ((partialV B)^[i] f) (uIn, ρ)| ≤ C_in * ε := by
  intro t ce ceSq α nR DB D hSub hSol hBg hBgSlope hBgR hMargin hWeighted hB hIncoming hJ hRange hConv
  intro D' DB' γ γε loss γbar γbarε chart chartε B Bε inv invε f fε g gε h hεbar N Nε
  have hSlope (p : ℝ × ℝ) (hp : p ∈ D) : 0 < partialV D rε p :=
    (by norm_num : (0 : ℝ) < 1/4).trans_le (hMargin p hp)
  obtain ⟨hCompact, hSlices⟩ := RiEps.epsilonRegion_compact_slices uIn t c Λ ε
  have hChart := Gt36.gt36_compact_chart hSol.2.1 hCompact hSlices
    (k := 3) hSol.2.2.2.1 hSlope
  obtain ⟨ef, eg, eh, en⟩ := frozenChart_fields hSol hSlope
    hChart.1.injOn (hChart.2.2.2.2.of_le (by norm_num))
  obtain ⟨hInj, hInv⟩ := mainNoncollapsing_paperBondiChart hBg.2.1
    (hBg.2.2.2.1.of_le (by norm_num)) hBgSlope
  obtain ⟨bf, bg, bh, bn⟩ := frozenChart_fields hBg hBgSlope hInj hInv
  have hReg := RiEps.bondiC3_orderedRegularity_of_solution hSol hCompact hSlices hSlope
  have hExact := epsilon_bondi_conversions hSol hMargin
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hReg.2.2.1
    · exact hReg.2.2.2.1
    · exact hReg.2.2.2.2.1
  · intro p hp q qe R u v X w
    have hpB := hSub hp
    have hpu : p.1 < 0 := hp.2.1.trans_lt (Elem.uEps_neg hε)
    have hpv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Λ ε p.1 hΛ hcε hpu)
    have hu : 0 < u := abs_pos.mpr hpu.ne
    have hv : 0 < v := abs_pos.mpr hpv.ne
    have hR : 0 ≤ R := hBgR p hpB
    have hD : regionIEpsSet c Λ uIn ε = D := frozenRegionIEps_eq c Λ uIn ε
    have bound := hWeighted p (hD.symm ▸ hp)
    dsimp only at bound
    rw [hD] at bound
    obtain ⟨_, _, _, _, _, hrSize, _, _, _, _, _, _, _, _, _, hGamma, _⟩ := bound
    have hrLe : rε p ≤ CF * u :=
      hrSize.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hv.le) hCF.le)
    have hGammaAbs : |γε p| ≤ CF * w := by
      have hpos : 0 < γε p := div_pos (hSol.2.2.2.2.2.1 p hp) (hSlope p hp)
      rw [abs_of_pos hpos]
      exact hGamma
    obtain ⟨hG₁,hG₂,hG₃,hH₀,hH₁,hH₂,hH₃,hF₁,hF₂,hF₃,hN₀,hN₁,hN₂⟩ := hB p hp
    obtain ⟨hGd₀,hGd₁,hGd₂,hHd₀,hHd₁,hHd₂,hFd₁,hFd₂,hNd₀,hNd₁⟩ := hJ p hp
    obtain ⟨hA, hN, hNV, hNVV⟩ := hExact p hp
    have widen {a b : ℝ} (hab : a ≤ CF * b) (hb : 0 ≤ b) : a ≤ C * b :=
      hab.trans (mul_le_mul_of_nonneg_right hFC hb)
    have invV (k : ℕ) : v ^ (-(k : ℝ)) = (v^k)⁻¹ := by
      rw [Real.rpow_neg hv.le, Real.rpow_natCast]
    have scalar (k : ℕ) := frozenBondi_scalar_weight (C := C) hu hv k
    have null (k : ℕ) (s : ℝ) :
        C / u^k * X^s = C * (u^(-(k : ℝ) + s) * v^(-s)) := by
      rw [show X = u/v from abs_div _ _]
      exact frozenBondi_null_weight hu hv k s
    have hAbs : |p.1 * p.2| = u*v := abs_mul _ _
    refine ⟨hA, ?_, hN, hNV, hNVV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk hk'
      interval_cases k
      · rw [show 1 - 1 = (0 : ℕ) by decide, scalar 0]
        rw [show ((partialV Bε)^[1] fε) qe = bondiDr1 D rε φε p from ef.2.1 hp,
          show ((partialV Bε)^[1] gε) qe = bondiDr1 D rε γε p from eg.2.1 hp,
          show ((partialV Bε)^[1] hεbar) qe = bondiDr1 D rε γbarε p from eh.2.1 hp]
        refine ⟨?_, ?_, ?_⟩
        · apply widen _ (by positivity)
          simpa only [hAbs, Real.mul_rpow hu.le hv.le, Nat.cast_zero, add_zero] using hF₁
        · convert widen hG₁ (by positivity) using 1
          all_goals first | rfl | (rw [pow_one, Real.rpow_neg hv.le, Real.rpow_one, div_eq_mul_inv] <;> ring)
        · calc
            _ ≤ CF * (rε p * w) := hH₁
            _ ≤ CF * ((CF * u) * w) := by gcongr
            _ = CF^2 * w * u := by ring
            _ ≤ _ := by simp only [pow_zero, div_one]; gcongr <;> positivity
      · rw [show 2 - 1 = (1 : ℕ) by decide, scalar 1]
        rw [show ((partialV Bε)^[2] fε) qe = bondiDr2 D rε φε p from ef.2.2.1 hp,
          show ((partialV Bε)^[2] gε) qe = bondiDr2 D rε γε p from eg.2.2.1 hp,
          show ((partialV Bε)^[2] hεbar) qe = bondiDr2 D rε γbarε p from eh.2.2.1 hp]
        refine ⟨?_, ?_, ?_⟩
        · apply widen _ (by positivity)
          norm_num [u,v] at hF₂ ⊢
          exact hF₂
        · convert widen hG₂ (by positivity) using 1
          all_goals first | rfl | (rw [div_eq_mul_inv, Real.rpow_neg hv.le, Real.rpow_two] <;> ring)
        · convert widen hH₂ (by positivity) using 1
          all_goals first | rfl | (rw [pow_one, div_eq_mul_inv, Real.rpow_neg hv.le, Real.rpow_one] <;> ring)
      · rw [show 3 - 1 = (2 : ℕ) by decide, scalar 2]
        rw [show ((partialV Bε)^[3] fε) qe = bondiDr3 D rε φε p from ef.2.2.2 hp,
          show ((partialV Bε)^[3] gε) qe = bondiDr3 D rε γε p from eg.2.2.2 hp,
          show ((partialV Bε)^[3] hεbar) qe = bondiDr3 D rε γbarε p from eh.2.2.2 hp]
        refine ⟨?_, ?_, ?_⟩
        · apply widen _ (by positivity)
          norm_num [u,v] at hF₃ ⊢
          exact hF₃
        · convert widen hG₃ (by positivity) using 1
          all_goals first | rfl | (rw [div_eq_mul_inv, ← invV 3] <;> norm_num <;> ring)
        · convert widen hH₃ (by positivity) using 1
          all_goals first | rfl | (rw [div_eq_mul_inv, Real.rpow_neg hv.le, Real.rpow_two] <;> ring)
    · rw [show gε qe = γε p from eg.1 hp]
      exact widen hGammaAbs (by positivity)
    · rw [show hεbar qe = γbarε p from eh.1 hp]
      exact hH₀.trans hFC
    · rw [show Nε qe = partialU D φε p from hN, div_eq_mul_inv, ← Real.rpow_one u, ← Real.rpow_neg hu.le]
      exact widen hN₀ (by positivity)
    · rw [show partialV Bε Nε qe = bondiDr1 D rε (partialU D φε) p from en.2.1 hp,
        null 2 (1/2)]
      apply widen _ (by positivity)
      norm_num [u,v] at hN₁ ⊢
      exact hN₁
    · rw [show ((partialV Bε)^[2] Nε) qe = bondiDr2 D rε (partialU D φε) p from en.2.2 hp,
        null 3 (3/2)]
      apply widen _ (by positivity)
      rw [hAbs, Real.mul_rpow hu.le hv.le] at hN₂
      norm_num [u,v] at hN₂ ⊢
      exact hN₂
    · intro i hi
      interval_cases i
      · rw [show ((partialV Bε)^[0] gε) qe = γε p from eg.1 hp,
          show ((partialV B)^[0] g) q = γ p from bg.1 hpB]
        convert widen hGd₀ (by positivity) using 1
        all_goals first | rfl | (norm_num [v, X, loss, nR] <;> ring)
      · rw [show ((partialV Bε)^[1] gε) qe = bondiDr1 D rε γε p from eg.2.1 hp,
          show ((partialV B)^[1] g) q = bondiDr1 DB r γ p from bg.2.1 hpB]
        convert widen hGd₁ (by positivity) using 1
        all_goals first | rfl | (norm_num [v, X, loss, nR] <;> ring)
      · rw [show ((partialV Bε)^[2] gε) qe = bondiDr2 D rε γε p from eg.2.2.1 hp,
          show ((partialV B)^[2] g) q = bondiDr2 DB r γ p from bg.2.2.1 hpB]
        convert widen hGd₂ (by positivity) using 1
        all_goals first | rfl | (norm_num [v, X, loss, nR] <;> ring)
    · rw [show hεbar qe = γbarε p from eh.1 hp, show h q = γbar p from bh.1 hpB]
      convert widen hHd₀ (by positivity) using 1 <;> first | rfl | ring
    · intro j hj hj'
      interval_cases j
      · rw [show ((partialV Bε)^[1] hεbar) qe = bondiDr1 D rε γbarε p from eh.2.1 hp,
          show ((partialV B)^[1] h) q = bondiDr1 DB r γbar p from bh.2.1 hpB,
          show ((partialV Bε)^[1] fε) qe = bondiDr1 D rε φε p from ef.2.1 hp,
          show ((partialV B)^[1] f) q = bondiDr1 DB r φ p from bf.2.1 hpB]
        constructor
        · convert widen hHd₁ (by positivity) using 1
          all_goals first | rfl | (norm_num [R, X, loss, nR] <;> ring)
        · convert widen hFd₁ (by positivity) using 1
          all_goals first | rfl | (norm_num [R, v, X, loss, nR] <;> ring)
      · rw [show ((partialV Bε)^[2] hεbar) qe = bondiDr2 D rε γbarε p from eh.2.2.1 hp,
          show ((partialV B)^[2] h) q = bondiDr2 DB r γbar p from bh.2.2.1 hpB,
          show ((partialV Bε)^[2] fε) qe = bondiDr2 D rε φε p from ef.2.2.1 hp,
          show ((partialV B)^[2] f) q = bondiDr2 DB r φ p from bf.2.2.1 hpB]
        constructor
        · convert widen hHd₂ (by positivity) using 1
          all_goals first | rfl | (
            norm_num [R, X, loss, nR] <;>
            rw [show c^2 + 2 - 1 = c^2 + 1 by ring] <;> ring)
        · convert widen hFd₂ (by positivity) using 1
          all_goals first | rfl | (norm_num [v, X, loss, nR] <;> ring)
    · rw [show Nε qe = partialU D φε p from hN, show N q = partialU DB φ p from bn.1 hpB]
      convert widen hNd₀ (by positivity) using 1 <;> ring
    · rw [show partialV Bε Nε qe = bondiDr1 D rε (partialU D φε) p from en.2.1 hp,
        show partialV B N q = bondiDr1 DB r (partialU DB φ) p from bn.2.1 hpB]
      convert widen hNd₁ (by positivity) using 1 <;> ring
  · intro ρ hρ k hk
    obtain ⟨⟨a,v⟩, hp, hq⟩ := hρ
    have ha : a = uIn := congrArg Prod.fst hq
    subst a
    rw [← hq]
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hIncoming v hp
    interval_cases k
    · exact (congrArg abs (ef.1 hp)).le.trans h₀
    · exact (congrArg abs (ef.2.1 hp)).le.trans h₁
    · exact (congrArg abs (ef.2.2.1 hp)).le.trans h₂
    · exact (congrArg abs (ef.2.2.2 hp)).le.trans h₃
  · intro ρ hρ
    obtain ⟨⟨a,v⟩, hp, hq⟩ := hρ
    have ha : a = uIn := congrArg Prod.fst hq
    subst a
    obtain ⟨v', hp', hr⟩ := hRange v hp
    have hEq : chart (uIn,v') = chartε (uIn,v) := Prod.ext rfl hr.symm
    have hq' : chart (uIn,v') = (uIn,ρ) := hEq.trans hq
    refine ⟨⟨(uIn,v'),hp',hq'⟩, ?_⟩
    intro i hi
    obtain ⟨hc₀,hc₁,hc₂⟩ := hConv v v' hp hp' hr
    interval_cases i
    · exact (congrArg abs (congrArg₂ (· - ·)
        ((congrArg fε hq.symm).trans (ef.1 hp))
        ((congrArg f hq'.symm).trans (bf.1 hp')))).le.trans hc₀
    · exact (congrArg abs (congrArg₂ (· - ·)
        ((congrArg (partialV Bε fε) hq.symm).trans (ef.2.1 hp))
        ((congrArg (partialV B f) hq'.symm).trans (bf.2.1 hp')))).le.trans hc₁
    · exact (congrArg abs (congrArg₂ (· - ·)
        ((congrArg ((partialV Bε)^[2] fε) hq.symm).trans (ef.2.2.1 hp))
        ((congrArg ((partialV B)^[2] f) hq'.symm).trans (bf.2.2.1 hp')))).le.trans hc₂

end CriticalCollapse.RIBridge
