module

public import CriticalCollapse.Proofs.NonColl.RealUniformBootstrap
public import CriticalCollapse.Proofs.NonColl.RealEnergySublevels
public import CriticalCollapse.Proofs.NonColl.RealContinuationBounds
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapClosureStep

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300 RiiOwnerA

/-- BS2 on a source-past subset of the actual real compact chart.
The incoming sublevel on every nested slice comes from the corresponding
point in that same past. The local energy estimates are applied only after
identifying the within-domain derivatives. -/
theorem l94Audit_realClosureStep {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ D Q S : Set (ℝ × ℝ),
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let m := 1 / (2 * (1 - c ^ 2))
      let w := fun q : ℝ × ℝ => (q.1,inverseVChart m q.2)
      let chart := fun p : ℝ × ℝ => (p.1,l94VChart m p.2)
      let RI := regionI c Λ uIn
      let θC := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ D Ω r φ → RI ⊆ D →
      HasCurveCData c Λ uIn RI A Ω r φ →
      (∀ t ∈ Ico uIn 0, t < vCurve c Λ t) →
      ContDiffOn ℝ 2 φa (regionII c Λ uIn) →
      MapsTo w Q D → MapsTo w Q (regionII c Λ uIn) → (∀ q ∈ Q, q.2 < 0) →
      S ⊆ D → S ⊆ regionII c Λ uIn → MapsTo chart S Q →
      (∀ p ∈ S, regionIIBootXi c Λ uIn p.1 p.2 ⊆ S) →
      (∀ i, ∀ p ∈ S, realBootstrapQII c Λ D Q Ω r φ φa i p ≤ 1) →
      ∀ i, ∀ p ∈ S, realBootstrapQII c Λ D Q Ω r φ φa i p ≤ 1 / 2 := by
  obtain ⟨UI,hUI,HI⟩ := l94Audit_realUniformBootstrapImprovements hc hc1 hΛ A hA
  obtain ⟨UT,hUT,HT⟩ := l94Audit_realTruncationInactive hc hc1 hΛ
  let UR := Riabc272.bootstrapThreshold Λ (c ^ 2) (Riid288.curveK c Λ)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1 (Riid288.curveK_pos c hΛ)
  refine ⟨min (min UI UT) UR,lt_min (lt_min hUI hUT) hUR,?_⟩
  intro uIn huIn D Q S Ω r φ m w chart RI θC φC φa
    hSol hRID hData hcurve hφa hQD hQR hneg hSD hSR hSQ hpast hsub
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,(min_le_left (min UI UT) UR).trans (min_le_left UI UT)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,(min_le_left (min UI UT) UR).trans (min_le_right UI UT)],huIn.2⟩
  have hc0 : 0 < c ^ 2 := by linarith
  have hcne := sq_pos_iff.mp hc0
  have hsmall : |uIn| ≤ UR := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1,min_le_right (min UI UT) UR]
  have hRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hsmall
  let ψ := fun q => φ (w q) - φa (w q)
  have hψ : ContDiffOn ℝ 2 ψ Q := l94Audit_realChartError hc1
    hSol.2.2.2.2.1 hφa hQD hQR hneg
  let δ₁ := l94Delta1 (1 - c ^ 2)
  let δ₂ := l94Delta2 (1 - c ^ 2)
  let V := l94VChart m
  let a := fun t => V (vCurve c Λ t)
  let b := fun W => uCurve c Λ (inverseVChart m W)
  have hgeo (q : ℝ × ℝ) (hq : q ∈ S) :
      max (partialV D r q) (1 / 8) = partialV D r q ∧
      |Ω q / partialV D r q - gammaA c Λ q| ≤ |q.1| ^ ((2 - alphaC c) / 2) *
        (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℝ))⁻¹ ∧
      |partialV D r q - dvRA c Λ q| ≤ |q.1| ^ ((2 - alphaC c) / 2) *
        (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2)) := by
    have hx := abs_pos.mpr (hSR hq).2.1.ne
    let T := 1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2)
    let G := |q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℝ)
    have hT : 0 < T := by dsimp [T]; positivity
    have hG : 0 < G := by dsimp [G]; positivity
    have h4 : |q.1| ^ (-((2 - alphaC c) / 2)) * T⁻¹ *
        |partialV D r q - dvRA c Λ q| ≤ 1 := by
      have H := hsub 3 q hq
      change |q.1| ^ (-(2 - alphaC c) / 2) * T⁻¹ * _ ≤ _ at H
      simpa only [neg_div] using H
    have hA4 := (normalized_source_bound_iff hx hT).1 h4
    rw [one_mul] at hA4
    have hmax := (HT uIn huT q (hSR hq) _ hA4).2
    have h3 : |q.1| ^ (-((2 - alphaC c) / 2)) * (G⁻¹)⁻¹ *
        |Ω q / partialV D r q - gammaA c Λ q| ≤ 1 := by
      have H := hsub 2 q hq
      change |q.1| ^ (-(2 - alphaC c) / 2) *
        (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℕ)) *
        |Ω q / max (partialV D r q) (1 / 8) - gammaA c Λ q| ≤ _ at H
      simpa only [G,neg_div,inv_inv,Real.rpow_two,hmax] using H
    have hA3 := (normalized_source_bound_iff hx (inv_pos.mpr hG)).1 h3
    rw [one_mul] at hA3
    exact ⟨hmax,hA3,hA4⟩
  have hchartSub (q : ℝ × ℝ) (hq : q ∈ S) :
      chart '' regionIIUVRect c Λ uIn q.1 q.2 ⊆ Q := by
    rintro z ⟨y,hy,rfl⟩
    exact hSQ (hpast q hq ((regionIIUVRect_eq_sourceSet c Λ uIn q.1 q.2).le hy))
  intro i p hp
  let E := regionIIBootXi c Λ uIn p.1 p.2
  let L := RI ∪ E
  have hES : E ⊆ S := hpast p hp
  have hLD : L ⊆ D := union_subset hRID (hES.trans hSD)
  have hL := riiBc_source_union_uniqueDiff hcne hΛ (hSR hp) hRI hcurve
  have hSolL := Model2.isDoubleNullSolution_mono hSol hLD hL
  have hvEq (q : ℝ × ℝ) (hq : q ∈ E) : partialV L r q = partialV D r q :=
    Model2.partialV_subset hLD hL (Or.inr hq)
      (hSol.2.2.2.1.differentiableOn (by norm_num) q (hSD (hES hq)))
  have hboot (q : ℝ × ℝ) (hq : q ∈ E) :
      |Ω q / partialV L r q - gammaA c Λ q| ≤ |q.1| ^ ((2 - alphaC c) / 2) *
        (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℝ))⁻¹ ∧
      |partialV L r q - dvRA c Λ q| ≤ |q.1| ^ ((2 - alphaC c) / 2) *
        (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2)) := by
    rw [hvEq q hq]
    exact (hgeo q (hES hq)).2
  have henergy (q : ℝ × ℝ) (hq : q ∈ E) :
      let F := chart '' regionIIUVRect c Λ uIn q.1 q.2
      ((∫ W in a q.1..V q.2, partialV F ψ (q.1,W) ^ 2) +
        (∫ t in q.1..b (V q.2), ∫ W in a t..V q.2, |t|⁻¹ * partialV F ψ (t,W) ^ 2) ≤ |q.1| ^ δ₁) ∧
      (∀ W ∈ Icc (a q.1) (V q.2),
        (∫ t in q.1..b W, |t| ^ (c ^ 2) * partialU F ψ (t,W) ^ 2) ≤ |q.1| ^ δ₂) := by
    intro F
    have hqS := hES hq
    obtain ⟨heV,heU⟩ := l94Audit_realEnergyCarrier hc hc1 hΛ (hSR hqS) hψ (hchartSub q hqS)
    change _ = (∫ W in a q.1..V q.2, partialV Q ψ (q.1,W) ^ 2) +
        (∫ t in q.1..b (V q.2), ∫ W in a t..V q.2, |t|⁻¹ * partialV Q ψ (t,W) ^ 2) at heV
    refine ⟨?_,?_⟩
    · rw [heV]
      have H := hsub 0 q hqS
      change |q.1| ^ (-δ₁) * _ ≤ 1 at H
      simpa only [inv_one,mul_one,one_mul] using
        (normalized_source_bound_iff (K := (1 : ℝ)) (abs_pos.mpr (hSR hqS).2.1.ne) one_pos).1
          (by simpa only [inv_one,mul_one] using H)
    · intro W hW
      rw [heU W hW]
      obtain ⟨hWboot,hWback⟩ := l94Audit_realSliceCorner hcne hc1 hΛ (hSR hqS) hW
      have H := hsub 1 (q.1,inverseVChart m W) (hpast q hqS hWboot)
      change |q.1| ^ (-δ₂) *
        (∫ t in q.1..b (V (inverseVChart m W)),
          |t| ^ (c ^ 2) * partialU Q ψ (t,V (inverseVChart m W)) ^ 2) ≤ 1 at H
      change V (inverseVChart m W) = W at hWback
      rw [hWback] at H
      simpa only [inv_one,mul_one,one_mul] using
        (normalized_source_bound_iff (K := (1 : ℝ)) (abs_pos.mpr (hSR hqS).2.1.ne) one_pos).1
          (by simpa only [inv_one,mul_one] using H)
  have hself : p ∈ E := ⟨hSR hp,le_rfl,
    (xi_vCurve_le_iff_le_uCurve hcne hΛ (hSR hp).2.1 (hSR hp).2.2.2).1 (hSR hp).2.2.1,le_rfl⟩
  have H := HI uIn huI Ω r φ p.1 p.2 (hSR hp) hSolL hData (fun q hq => by simpa only [Real.rpow_two] using hboot q hq) henergy p hself
  obtain ⟨heV,heU⟩ := l94Audit_realEnergyCarrier hc hc1 hΛ (hSR hp) hψ (hchartSub p hp)
  have hx := abs_pos.mpr (hSR hp).2.1.ne
  have hVp : V p.2 ∈ Icc (a p.1) (V p.2) :=
    ⟨(l94Audit_realTriangle hc hc1 hΛ (hSR hp)).2.1,le_rfl⟩
  have hT : 0 < 1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2) := by positivity
  have hG : 0 < |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℝ) := by positivity
  fin_cases i
  · change |p.1| ^ (-δ₁) * _ ≤ _
    have HH := H.1
    rw [heV] at HH
    simpa only [inv_one,mul_one] using
      (normalized_source_bound_iff hx one_pos).2 (by simpa only [mul_one] using HH)
  · change |p.1| ^ (-δ₂) * _ ≤ _
    have HH := H.2.1 _ hVp
    rw [heU _ hVp] at HH
    simpa only [inv_one,mul_one] using
      (normalized_source_bound_iff hx one_pos).2 (by simpa only [mul_one] using HH)
  · have HH := H.2.2.1
    rw [hvEq p hself] at HH
    have HK := (normalized_source_bound_iff hx (inv_pos.mpr hG)).2 (by simpa only [Real.rpow_two] using HH)
    change |p.1| ^ (-(2 - alphaC c) / 2) *
      (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ)) *
      |Ω p / max (partialV D r p) (1 / 8) - gammaA c Λ p| ≤ _
    simpa only [neg_div,inv_inv,Real.rpow_two,(hgeo p hp).1] using HK
  · have HH := H.2.2.2
    rw [hvEq p hself] at HH
    have HK := (normalized_source_bound_iff hx hT).2 HH
    change |p.1| ^ (-(2 - alphaC c) / 2) *
      (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))⁻¹ * |partialV D r p - dvRA c Λ p| ≤ _
    simpa only [neg_div] using HK

end CriticalCollapse.NonColl
