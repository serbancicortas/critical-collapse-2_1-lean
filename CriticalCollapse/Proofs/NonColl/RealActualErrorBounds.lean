module

public import CriticalCollapse.Proofs.NonColl.RealSourceChartInputs
public import CriticalCollapse.Proofs.NonColl.RealEnergyErrorDV
public import CriticalCollapse.Proofs.NonColl.RealEnergyErrorDu
public import CriticalCollapse.Proofs.NonColl.RealPhysicalError

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Rii283 RiiX2 Riixi300

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4; source L.1638–1675):
both full weighted physical error bulk estimates for the actual real solution.
All coefficient, forcing, scalar and chart inputs are derived internally from
the original source data and literal bootstrap hypotheses. -/
theorem l94Audit_realActualErrorBounds {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let RI := regionI c Λ uIn
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w := fun p : ℝ × ℝ => (p.1,RiiX2.inverseVChart m p.2)
      let ψ := fun q : ℝ × ℝ => φ (w q) - φa (w q)
      let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let b : ℝ → ℝ := fun W => uCurve c Λ (RiiX2.inverseVChart m W)
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' Rii283.regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (a p.1) V, (∫ t in p.1..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₂)) →
      ∀ p ∈ E, vCurve c Λ p.1 < p.2 →
      let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn p.1 p.2
      let R := regionII c Λ uIn
      let Fa := fun q : ℝ × ℝ =>
        2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
          (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
      let Err := fun q : ℝ × ℝ =>
        -Fa q - ((r q)⁻¹ * partialU D r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV D φ q -
          ((r q)⁻¹ * partialV D r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU D φ q
      let ρ := fun q : ℝ × ℝ => |q.2| ^ (2 * m - 1)
      let B := fun G : ℝ × ℝ → ℝ => ∫ t in p.1..b (l94VChart m p.2),
        ∫ W in a t..l94VChart m p.2, G (t,W)
      B (fun q => |ρ q * Err (w q) * partialV S ψ q|) ≤
        C * (|p.1| ^ (δ₁ / 2 + 1 + (4 * m - 1) / (8 * m ^ 2)) +
          |p.1| ^ (δ₁ + c ^ 2 + 1) +
          |p.1| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) +
          |p.1| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) +
          |p.1| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2)) ∧
      B (fun q => |q.1| ^ (c ^ 2) * |ρ q * Err (w q) * partialU S ψ q|) ≤
        C * (|p.1| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) +
          |p.1| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) +
          |p.1| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) +
          |p.1| ^ (δ₂ + 3 - alphaC c + c ^ 2) +
          |p.1| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)) := by
  intro m
  obtain ⟨UI,hUI,L,hL,HI⟩ := l94Audit_realSourceChartInputs hc hc1 hΛ A hA
  obtain ⟨UW,hUW,HW⟩ := l94Audit_realBootstrapWave hc hc1 hΛ A hA
  obtain ⟨UC,hUC,CC,_,HC⟩ := l94Audit_realScalarCurve hc hc1 hΛ A hA
  obtain ⟨CV,hCV,HV⟩ := l94Audit_realEnergyErrorDV hc hc1 hΛ hL
  obtain ⟨CU,hCU,HU⟩ := l94Audit_realEnergyErrorDu hc hc1 hΛ hL
  have hcn : c ≠ 0 := (l94Audit_sourceParameters hc hc1).2.2.2
  have hm : 0 < m := (l94Audit_sourceParameters hc hc1).2.1
  let UR := Riabc272.bootstrapThreshold Λ (c ^ 2) (Riid288.curveK c Λ)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1 (Riid288.curveK_pos c hΛ)
  obtain ⟨U,hU,Hcut⟩ := RiiOwnerA.common_positive_cutoff [1,UI,UW,UC,UR] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact one_pos | assumption)
  let C := max CV CU
  refine ⟨U,hU,C,lt_max_of_lt_left hCV,?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hData hBoot θC φC φa w ψ a b δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,Hcut UI (by simp)],huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨by linarith [huIn.1,Hcut UW (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,Hcut UC (by simp)],huIn.2⟩
  have hsmall : |uIn| ≤ UR := by rw [abs_of_neg huIn.2]; linarith [huIn.1,Hcut UR (by simp)]
  have hRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hsmall
  have hsolRI := Model2.isDoubleNullSolution_mono hSol subset_union_left hRI
  have hApprox : ContDiffOn ℝ 1 φa (regionII c Λ uIn) := (HC uIn huC Ω2 r φ hsolRI hData).1
  have hInputs := HI uIn huI Ω2 r φ uTilde vTilde hTilde hSol hData hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have hWave := HW uIn huW Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  intro p hp hwidth S R Fa Err ρ B
  obtain ⟨hS,_,hψ,_⟩ := hWave p hp hwidth
  obtain ⟨hF,ha,hb,hθ,hη,hbounds⟩ := hInputs p hp
  have hp1 : |p.1| ≤ 1 := by rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1,huIn.1,Hcut 1 (by simp)]
  have hGeom := l94Audit_realTriangle hc hc1 hΛ hp.1
  have hflux0 : 0 ≤ ∫ W in a p.1..l94VChart m p.2, partialV S ψ (p.1,W) ^ 2 := by
    apply intervalIntegral.integral_nonneg hGeom.2.1
    intro W hW
    positivity
  have hA1 : B (fun q => |q.1|⁻¹ * partialV S ψ q ^ 2) ≤ |p.1| ^ δ₁ := by
    have H := (hEnergy p hp).1
    change (∫ W in a p.1..l94VChart m p.2, partialV S ψ (p.1,W) ^ 2) +
      B (fun q => |q.1|⁻¹ * partialV S ψ q ^ 2) ≤ _ at H
    linarith
  have heU := (contDiffOn_partialU (n := 1) hψ hS).continuousOn
  have heV := (contDiffOn_partialV (n := 1) hψ hS).continuousOn
  have H₁ := HV uIn p.1 p.2 δ₁ δ₂ hp.1 hp1 _ _ _ _ _ (partialU S ψ) (partialV S ψ)
    hF ha hb hθ hη heU heV hbounds hA1 (hEnergy p hp).2
  have H₂ := HU uIn p.1 p.2 δ₁ δ₂ hp.1 hp1 _ _ _ _ _ (partialU S ψ) (partialV S ψ)
    hF ha hb hθ hη heU heV hbounds hA1 (hEnergy p hp).2
  have hwB : MapsTo w S (regionIIUVRect c Λ uIn p.1 p.2) := by
    rintro q ⟨z,hz,rfl⟩
    have heq : inverseVChart m (l94VChart m z.2) = z.2 :=
      (l94Audit_chartInverse hm).2.2.1 z.2 hz.1.2.2.2
    change (z.1,inverseVChart m (l94VChart m z.2)) ∈ _
    rw [heq]
    exact hz
  have hwE : MapsTo w S E := by
    intro q hq
    have H : regionIIUVRect c Λ uIn p.1 p.2 ⊆ E := by
      rw [regionIIUVRect_eq_sourceSet]
      exact Rii283.Bulk.sourceBoot_subset hcn hΛ hTilde hp
    exact H (hwB hq)
  have hwD : MapsTo w S D := fun q hq => Or.inr (hwE hq)
  have hwR : MapsTo w S R := fun q hq => (hwE hq).1
  let ar := fun q : ℝ × ℝ => (r q)⁻¹ * partialU D r q - (-q.1 / 2)⁻¹ * (-(1 / 2))
  let br := fun q : ℝ × ℝ => (r q)⁻¹ * partialV D r q - (-q.1 / 2)⁻¹ * dvRA c Λ q
  let Ech := fun q => -(ρ q * Fa (w q)) - (2 * m)⁻¹ * ar (w q) *
    (partialV S ψ q + 2 * m * ρ q * partialV R φa (w q)) -
    (ρ q * br (w q)) * (partialU S ψ q + partialU R φa (w q))
  have hId : EqOn Ech (fun q => ρ q * Err (w q)) S := by
    intro q hq
    exact (l94Audit_realWeightedError hm hS (fun q hq => (hGeom.2.2.1 q hq).2)
      hwD hwR φ φa Fa ar br (hSol.2.2.2.2.1.differentiableOn (by norm_num))
      (hApprox.differentiableOn one_ne_zero) q hq).symm
  have eqV : B (fun q => |Ech q * partialV S ψ q|) =
      B (fun q => |ρ q * Err (w q) * partialV S ψ q|) :=
    l94Audit_realBulkCongr hc hc1 hΛ hp.1
      (f := fun q => |Ech q * partialV S ψ q|)
      (g := fun q => |ρ q * Err (w q) * partialV S ψ q|)
      (fun q hq => by dsimp only; rw [hId hq])
  have eqU : B (fun q => |q.1| ^ (c ^ 2) * |Ech q * partialU S ψ q|) =
      B (fun q => |q.1| ^ (c ^ 2) * |ρ q * Err (w q) * partialU S ψ q|) :=
    l94Audit_realBulkCongr hc hc1 hΛ hp.1
      (f := fun q => |q.1| ^ (c ^ 2) * |Ech q * partialU S ψ q|)
      (g := fun q => |q.1| ^ (c ^ 2) * |ρ q * Err (w q) * partialU S ψ q|)
      (fun q hq => by dsimp only; rw [hId hq])
  change B (fun q => |Ech q * partialV S ψ q|) ≤ _ at H₁
  change B (fun q => |q.1| ^ (c ^ 2) * |Ech q * partialU S ψ q|) ≤ _ at H₂
  rw [eqV] at H₁
  rw [eqU] at H₂
  exact ⟨H₁.trans (mul_le_mul_of_nonneg_right (le_max_left CV CU) (by positivity)),
    H₂.trans (mul_le_mul_of_nonneg_right (le_max_right CV CU) (by positivity))⟩

end CriticalCollapse.NonColl
