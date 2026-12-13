module

public import CriticalCollapse.Proofs.BnChainA.SourceChartContinuation

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Geom Gcc258 LocRi191 DoubleNull BnChainB

/-- Graph nodes BNASM-B2 and BNASM-C0, actual BNC-01 chart factors
. One positive finite coefficient, chosen before
all solution fields, bounds the forward and inverse first derivatives
on the fixed compact source range. The reciprocal identities and bounds
are proved for the constructed chart, including the seam and endpoints. -/
theorem bnasm_fixed_chart_factors {n : ℕ} (hn : 1 ≤ n)
    {vStar A B : ℝ} (hvStar : vStar < 0) (hAB : A < B) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc A B
    let J' := Icc (H A) (H B)
    let G := Function.invFunOn H J
    ∃ C > 0, ∀ V ∈ J,
      0 < derivWithin H J V ∧ 0 < derivWithin G J' (H V) ∧
      derivWithin H J V ≤ C ∧ derivWithin G J' (H V) ≤ C ∧
      C⁻¹ ≤ derivWithin H J V ∧ C⁻¹ ≤ derivWithin G J' (H V) ∧
      derivWithin G J' (H V)*derivWithin H J V=1 := by
  intro H J J' G
  obtain ⟨hd,C,hC,hbounds⟩ := bnc01_common_compact_charts hn hvStar hAB
  refine ⟨C,hC,?_⟩
  intro V hV
  have hHV : H V ∈ J' := hd.mapsTo hV
  have hF : 0 < derivWithin H J V := hd.derivWithin_pos (by norm_num) hV
  have hG : 0 < derivWithin G J' (H V) := hd.symm.derivWithin_pos (by norm_num) hHV
  have hFb : derivWithin H J V ≤ C := (le_abs_self _).trans (by
    simpa only [iteratedDerivWithin_one] using (hbounds 1 (by norm_num)).1 V hV)
  have hGb : derivWithin G J' (H V) ≤ C := (le_abs_self _).trans (by
    simpa only [iteratedDerivWithin_one] using (hbounds 1 (by norm_num)).2 (H V) hHV)
  have hi : derivWithin G J' (H V)*derivWithin H J V=1 :=
    hd.derivWithin_inv_mul (by norm_num) hV
  have hFl : C⁻¹ ≤ derivWithin H J V := by
    rw [inv_eq_one_div,div_le_iff₀ hC]
    calc
      1 = derivWithin G J' (H V)*derivWithin H J V := hi.symm
      _ ≤ C*derivWithin H J V := mul_le_mul_of_nonneg_right hGb hF.le
      _ = derivWithin H J V*C := mul_comm _ _
  have hGl : C⁻¹ ≤ derivWithin G J' (H V) := by
    rw [inv_eq_one_div,div_le_iff₀ hC]
    rw [← hi]
    exact mul_le_mul_of_nonneg_left hFb hG.le
  exact ⟨hF,hG,hFb,hGb,hFl,hGl,hi⟩

/-- Graph nodes BNASM-B2 and BNASM-C0, covariance on the actual retained
source region. The lapse and within-domain
radius derivative belong to ONE solution and its explicit pullback.
A source lapse upper bound and a source radial lower bound transfer
with a fixed chart coefficient, without assumed covariance identities.
This does not supply the outstanding regional bootstrap applications. -/
theorem bnasm_actual_chart_bounds {n : ℕ} (hn : 1 ≤ n)
    {uIn uS vStar B : ℝ} (hu : uIn < uS) (hS : uS ≤ vStar)
    (hvStar : vStar < 0) (hB : 0 ≤ B) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (B0.b0VGamma n uIn) B
    let J' := Icc uIn (H B)
    let G := Function.invFunOn H J
    let K := kM uIn uS (H B)
    let S := bndRetainedOldV n uIn uS B
    ∃ C > 0, ∀ (Λ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ K Ω r φ → ∀ p ∈ S,
      paperChartLapse J H Ω p=Ω (p.1,H p.2)*derivWithin H J p.2 ∧
      partialV K r (p.1,H p.2)=derivWithin G J' (H p.2)*
        partialV S (paperChartField H r) p ∧
      (∀ A : ℝ, paperChartLapse J H Ω p ≤ A → Ω (p.1,H p.2) ≤ A*C) ∧
      (∀ c : ℝ, 0 ≤ c → c ≤ partialV S (paperChartField H r) p →
        c/C ≤ partialV K r (p.1,H p.2)) := by
  intro H J J' G K S
  have hAB : B0.b0VGamma n uIn < B :=
    (B0.b0Vchart_neg ((hu.le.trans hS).trans_lt hvStar)).trans_le hB
  obtain ⟨C,hC,hfactor⟩ := bnasm_fixed_chart_factors hn hvStar hAB
  have hcentre : H (B0.b0VGamma n uIn)=uIn :=
    bnc01_common_centre hn hvStar (hu.le.trans hS)
  change bnc01CommonCoordinate n vStar (B0.b0VGamma n uIn)=uIn at hcentre
  rw [hcentre] at hfactor
  refine ⟨C,hC,?_⟩
  intro Λ Ω r φ hs p hp
  obtain ⟨he,hchart⟩ := bndO1_source_chart hn hu hS hvStar hB
  have hc := bn05_paper_representation (by rwa [he] : IsNullReparam 4 id id H G
    (Icc uIn uS) (Icc uIn uS) J J'
    (paperChartDomain (Icc uIn uS) J H K) K) hs
  rw [he] at hc
  have hd := (partials_r_of_reparam (k := 3) hchart (by norm_num) hc.2.1
    (hc.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hp).2
  change partialV K r (p.1,H p.2)=derivWithin G J' (H p.2)*
    partialV S (paperChartField H r) p at hd
  have hf := hfactor p.2 (hchart.sub hp).2
  have hΩ : 0 < Ω (p.1,H p.2) := hs.2.2.2.2.2.1 _ (hchart.mem_image hp).1
  have hΩsource : 0 < paperChartLapse J H Ω p := mul_pos hΩ hf.1
  have hLapse : Ω (p.1,H p.2)=paperChartLapse J H Ω p*derivWithin G J' (H p.2) := by
    change Ω (p.1,H p.2)=
      (Ω (p.1,H p.2)*derivWithin H J p.2)*derivWithin G J' (H p.2)
    rw [mul_assoc,mul_comm (derivWithin H J p.2),hf.2.2.2.2.2.2,mul_one]
  refine ⟨rfl,hd,?_,?_⟩
  · intro A hA
    rw [hLapse]
    exact (mul_le_mul_of_nonneg_left hf.2.2.2.1 hΩsource.le).trans
      (mul_le_mul_of_nonneg_right hA hC.le)
  · intro c hc0 hcr
    rw [hd]
    calc
      c/C = C⁻¹*c := by ring
      _ ≤ derivWithin G J' (H p.2)*c := mul_le_mul_of_nonneg_right hf.2.2.2.2.2.1 hc0
      _ ≤ derivWithin G J' (H p.2)*partialV S (paperChartField H r) p :=
        mul_le_mul_of_nonneg_left hcr hf.2.1.le

end CriticalCollapse.BnChainA
