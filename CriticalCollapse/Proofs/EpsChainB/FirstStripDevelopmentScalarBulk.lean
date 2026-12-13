module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastScalarBulkBound
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set Geom NCData Elem MeasureTheory

/-- RR-64-B1, source L.1601. The covered-strip scalar bulk bound has
the same value in the derivative domains of the entire mixed
development. This is the physical scalar input to the Xi/J estimate
on each covered past. -/
theorem firstStrip_developmentScalarBulk {n Λ M : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {c eps uIn : ℝ}, 0 < eps →
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let t := uEps eps
      let S := {z : ℝ × ℝ | z ∈ regionIIEps uIn t c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps t}
      let F := fun z : ℝ × ℝ => (z.1,negativePowerChart b z.2)
      let w := fun z : ℝ × ℝ => (z.1,negativePowerChart b⁻¹ z.2)
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun V : ℝ => -(|V|/K)^(1/β)
      3/4 ≤ a → a < 1 → 15/4 ≤ m → m ≤ n →
      ∀ {P D : Set (ℝ × ℝ)} {Ω r φ Φ : ℝ × ℝ → ℝ},
      IsBPast P D → S ⊆ P →
      let B := S ∩ D
      let T := F '' B
      let ψ := fun z => φ (w z)-Φ z
      let f := partialU T ψ
      let g := partialV T ψ
      IsDoubleNullSolution 2 Λ D Ω r φ → UniqueDiffOn ℝ B →
      ContDiffOn ℝ 2 Φ T →
      ∀ p ∈ B, |p.1| ≤ 1 →
      let q := F p
      let Q := {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2}
      (∀ z ∈ Q, |partialU T Φ z| ≤ M*|z.1|⁻¹ ∧
        |partialV T Φ z| ≤ M*(|z.1|^(-(1/2:ℝ))*|z.2|^(m-1))) →
      (∫ z in Q, |z.1|⁻¹*(g z)^2) ≤ |p.1|^(2+(4*m-1)/(8*m^2)) →
      (∀ V ∈ Icc (VC q.1) q.2, (∫ u in q.1..uC V, |u|^a*(f (u,V))^2) ≤
        |p.1|^((5*m-1)/(4*m^2))) →
      (∫ s in p.1..uCurve d Λ p.2, ∫ y in vCurve d Λ s..p.2,
        |partialU D φ (s,y)*partialV D φ (s,y)|) ≤ C*|p.1|^β := by
  obtain ⟨C,hC,H⟩ := firstStrip_pastScalarBulkBound hn hΛ hM
  refine ⟨C,hC,?_⟩
  intro c eps uIn he d a b m β K t S F w VC uC ha ha₁ hm hmn P D Ω r φ Φ
    hPast hSP B T ψ f g hSol hB hΦ p hp hp₁ q Q hGrad hA1 hA2
  have hc := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have ht := uEps_neg he
  have hCap := vCurveEps_neg c Λ eps t hΛ hc ht
  have hb := sub_pos.mpr ha₁
  have hq : q ∈ T := mem_image_of_mem F hp
  have hQ : Q ⊆ T := firstStrip_powerPastStable hΛ he ha ha₁ hPast hSP q hq
  have hsolB := Model2.isDoubleNullSolution_mono hSol (inter_subset_right : B ⊆ D) hB
  have Hbulk := H (c := c) (eps := eps) (uIn := uIn) he
    (D := B) inter_subset_left ha ha₁ hm hmn hsolB hΦ q hq hp₁ hQ hGrad hA1 hA2
  have hpv : p.2 < 0 := hp.1.2.trans_lt hCap
  have hpu : p.1 < 0 := hp.1.1.2.1.trans_lt ht
  have hBack : negativePowerChart b⁻¹ q.2 = p.2 :=
    negativePowerChart_inverse hb.ne' hpv
  change (∫ s in p.1..uCurve d Λ (negativePowerChart b⁻¹ q.2),
    ∫ y in vCurveEps c Λ eps s..negativePowerChart b⁻¹ q.2,
      |partialU B φ (s,y)*partialV B φ (s,y)|) ≤ C*|p.1|^β at Hbulk
  rw [hBack] at Hbulk
  have hvc := congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps)
  have hLow : p.1 ≤ uCurve d Λ p.2 :=
    (Riixi300.xi_vCurve_le_iff_le_uCurve hc hΛ hpu hpv).mp ((hvc p.1) ▸ hp.1.1.2.2.1)
  have hCurveT : uCurve d Λ p.2 ≤ t := by
    have hCut := (Riixi300.xi_vCurve_le_iff_le_uCurve hc hΛ
      (Riixi300.xi_uCurve_neg_of_neg hc hΛ hpv)
      (Riixi300.xi_vCurve_neg_of_neg hc hΛ ht)).1
    rw [Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hpv,
        Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hΛ ht] at hCut
    exact hCut ((hvc t) ▸ hp.1.2)
  refine le_trans (le_of_eq ?_) Hbulk
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hLow] at hs
  dsimp only
  rw [hvc s]
  have hs₀ := (hs.2.trans hCurveT).trans_lt ht
  have hsV := (Riixi300.xi_vCurve_le_iff_le_uCurve hc hΛ hs₀ hpv).mpr hs.2
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hsV] at hy
  have hS : (s,y) ∈ S :=
    ⟨⟨hp.1.1.1.trans hs.1,hs.2.trans hCurveT,(hvc s).symm ▸ hy.1,hy.2.trans hpv.le⟩,
      hy.2.trans hp.1.2⟩
  have hz : (s,y) ∈ B := ⟨hS,hPast.2 p hp.2 (s,y) (hSP hS) ⟨hs.1,hy.2⟩⟩
  have hφ := hSol.2.2.2.2.1.differentiableOn (by norm_num) (s,y) hz.2
  change |partialU D φ (s,y)*partialV D φ (s,y)| =
    |partialU B φ (s,y)*partialV B φ (s,y)|
  rw [Model2.partialU_subset inter_subset_right hB hz hφ,
      Model2.partialV_subset inter_subset_right hB hz hφ]

end CriticalCollapse.EpsChainB
