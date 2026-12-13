module

public import CriticalCollapse.Proofs.NonColl.RealEnergyInequalities
public import CriticalCollapse.Proofs.NonColl.RealEnergySmallness
public import CriticalCollapse.Proofs.NonColl.RealActualErrorBounds
public import CriticalCollapse.Proofs.NonColl.RealBoundaryFlux
public import CriticalCollapse.Proofs.NonColl.RealEnergyQuadraticRows
public import CriticalCollapse.Proofs.NonColl.RealIncomingCrossEnergy
public import CriticalCollapse.Proofs.NonColl.RealEnergyRestriction

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3–3.4; source L.1631–1677):
both strict half-energy improvements for the actual real-parameter fields.
The source curve-data constant A is standing before the cutoff. All
coefficient, forcing, wave, flux and chart identifications are derived
internally; the remaining bootstrap construction is a separate obligation. -/
theorem l94Audit_realActualEnergyClosure {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    let δ₁ := l94Delta1 (1 - c ^ 2)
    let δ₂ := l94Delta2 (1 - c ^ 2)
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde,vTilde) ∈ regionII c Λ uIn →
      let RI := regionI c Λ uIn
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w := fun q : ℝ × ℝ => (q.1,inverseVChart m q.2)
      let ψ := fun q : ℝ × ℝ => φ (w q) - φa (w q)
      let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
      (∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (a p.1) V, (∫ t in p.1..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₂)) →
      ∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ (1 / 2) * |p.1| ^ δ₁) ∧
        (∫ t in p.1..b V, |t| ^ (c ^ 2) * partialU S ψ (t,V) ^ 2) ≤ (1 / 2) * |p.1| ^ δ₂ := by
  intro m δ₁ δ₂
  let t := 1 - c ^ 2
  have ht : 0 < t := sub_pos.mpr hc1
  have ht4 : t ≤ 1 / 4 := by dsimp only [t]; linarith
  have htsq : t ^ 2 ≤ t / 4 := by nlinarith
  have hcn : c ≠ 0 := (l94Audit_sourceParameters hc hc1).2.2.2
  have hm : 0 < m := (l94Audit_sourceParameters hc hc1).2.1
  have hα : alphaC c = l94Alpha t := by dsimp [l94Alpha,l94Q,alphaC,t]; ring
  have hδ₁ : 2 - alphaC c < δ₁ := by
    rw [hα]
    change 2 - l94Alpha t < l94Delta1 t
    dsimp [l94Alpha,l94Q,l94Delta1]
    nlinarith only [ht,ht4,htsq]
  have hδ₂ : 0 < δ₂ := by
    dsimp [δ₂,l94Delta2]
    change 0 < 5 * t / 2 - t ^ 2
    nlinarith only [ht,ht4,htsq]
  have hcross : 0 < δ₁ + c ^ 2 - 1 := by
    dsimp [δ₁,l94Delta1]
    change 0 < 2 + t - t ^ 2 / 2 + c ^ 2 - 1
    nlinarith only [ht,htsq,hc]
  let κ := m * (4 : ℝ) ^ (-2 * c ^ 2) * |Λ| / (c ^ 2 + 2)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
  have hK : 0 < K := Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _
  let CI := (K + (δ₁ + c ^ 2 - 1)⁻¹) / 2
  have hCI : 0 < CI := by dsimp only [CI]; positivity
  obtain ⟨UE,hUE,CE,hCE,HE⟩ := l94Audit_realActualErrorBounds hc hc1 hΛ A hA
  obtain ⟨UB,hUB,CB,hCB,HB⟩ := l94Audit_realBoundaryFlux hc hc1 hΛ A hA
  obtain ⟨UW,hUW,HW⟩ := l94Audit_realBootstrapWave hc hc1 hΛ A hA
  obtain ⟨CQ,hCQ,HQ⟩ := l94Audit_realEnergyQuadraticRows hc hc1 hΛ
  let C := CB + κ * CQ + 2 * m * CQ + 2 * m * CE + CI
  have hC : 0 < C := by dsimp only [C]; positivity
  have hκCQ : 0 ≤ κ * CQ := mul_nonneg hκ hCQ.le
  have hmCQ : 0 ≤ 2 * m * CQ := by positivity
  have hmCE : 0 ≤ 2 * m * CE := by positivity
  have hCB' : CB ≤ C := by dsimp only [C]; linarith only [hκCQ,hmCQ,hmCE,hCI]
  have hCQκ : κ * CQ ≤ C := by dsimp only [C]; linarith only [hCB,hmCQ,hmCE,hCI]
  have hCQm : 2 * m * CQ ≤ C := by dsimp only [C]; linarith only [hCB,hκCQ,hmCE,hCI]
  have hCE' : 2 * m * CE ≤ C := by dsimp only [C]; linarith only [hCB,hκCQ,hmCQ,hCI]
  have hCI' : CI ≤ C := by dsimp only [C]; linarith only [hCB,hκCQ,hmCQ,hmCE]
  obtain ⟨UN,hUN,HN⟩ := l94Audit_realEnergySmallness hc hc1 C hC
  obtain ⟨U,hU,Hcut⟩ := RiiOwnerA.common_positive_cutoff [1,UE,UB,UW,UN] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact one_pos | assumption)
  refine ⟨U,hU,?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hData hBoot θC φC φa w ψ a b hEnergy p hp V S
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1,Hcut UE (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,Hcut UB (by simp)],huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨by linarith [huIn.1,Hcut UW (by simp)],huIn.2⟩
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1,huIn.1,Hcut 1 (by simp)]
  have hxN : |p.1| ≤ UN := by rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1,huIn.1,Hcut UN (by simp)]
  have hGeom := l94Audit_realTriangle hc hc1 hΛ hp.1
  by_cases hwidth : vCurve c Λ p.1 < p.2
  · obtain ⟨hS,_,hψ,hWave,_⟩ := HW uIn huW Ω2 r φ uTilde vTilde hTilde hSol hData hBoot p hp hwidth
    let R := regionII c Λ uIn
    let Fa := fun q : ℝ × ℝ =>
      2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
    let Err := fun q : ℝ × ℝ =>
      -Fa q - ((r q)⁻¹ * partialU D r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV D φ q -
        ((r q)⁻¹ * partialV D r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU D φ q
    let G := fun q : ℝ × ℝ => |q.2| ^ (2 * m - 1) * Err (w q)
    let B := fun F : ℝ × ℝ → ℝ => ∫ s in p.1..b V, ∫ W in a s..V, F (s,W)
    let eU := partialU S ψ
    let eV := partialV S ψ
    have HI := l94Audit_realEnergyInequalities hc hc1 hΛ hp.1 hwidth ψ (Err ∘ w) hψ hWave
    have HErr := HE uIn huE Ω2 r φ uTilde vTilde hTilde hSol hData hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy p hp hwidth
    obtain ⟨_,hbV,_,hbU,hpowU⟩ := HB uIn huB Ω2 r φ uTilde vTilde hTilde hSol hData p hp
    have hflux0 : 0 ≤ ∫ W in a p.1..V, eV (p.1,W) ^ 2 := by
      apply intervalIntegral.integral_nonneg hGeom.2.1
      intro W _
      positivity
    have hA1 : B (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |p.1| ^ δ₁ := by
      have H := (hEnergy p hp).1
      change (∫ W in a p.1..V, eV (p.1,W) ^ 2) + B (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ _ at H
      linarith only [H,hflux0]
    have heU : ContinuousOn eU S := (contDiffOn_partialU (n := 1) hψ hS).continuousOn
    have heV : ContinuousOn eV S := (contDiffOn_partialV (n := 1) hψ hS).continuousOn
    have HQuadratic := HQ uIn p.1 p.2 δ₁ δ₂ hp.1 hx1 eU eV heU heV hA1 (hEnergy p hp).2
    have hFlux := l94Audit_realFixedFlux hc hc1 hΛ hp.1 ψ hψ (δ := δ₁) (by
      intro s hs
      have hsS : (s,V) ∈ S := (hGeom.2.2.2.2.1 V ⟨hGeom.2.1,le_rfl⟩).2.2 s hs
      have hwS : w (s,V) ∈ regionIIUVRect c Λ uIn p.1 p.2 := by
        obtain ⟨z,hz,hzEq⟩ := hsS
        have heq : w (z.1,l94VChart m z.2) = z := Prod.ext rfl
          ((l94Audit_chartInverse hm).2.2.1 z.2 hz.1.2.2.2)
        rw [← hzEq,heq]
        exact hz
      have hwE : w (s,V) ∈ E := by
        have hsub : regionIIUVRect c Λ uIn p.1 p.2 ⊆ E := by
          rw [regionIIUVRect_eq_sourceSet]
          exact Bulk.sourceBoot_subset hcn hΛ hTilde hp
        exact hsub hwS
      have heqV : inverseVChart m V = p.2 := (l94Audit_chartInverse hm).2.2.1 p.2 hp.1.2.2.2
      have H := (hEnergy (w (s,V)) hwE).1
      simpa only [w,heqV,Prod.fst,Prod.snd] using H)
    have HCross := l94Audit_realIncomingCrossEnergy hc hc1 hΛ hp.1 hcross heU heV hFlux (hEnergy p hp).2
    have hfirst : (4 * m - 1) / (8 * m ^ 2) = t - t ^ 2 / 2 := by
      dsimp only [m,t]
      field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
      ring
    have hboundary : 2 + (4 * m - 1) / (4 * m ^ 2) = 2 + 2 * t - t ^ 2 := by
      dsimp only [m,t]
      field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
      ring
    have hbV' : (∫ W in a p.1..V, eV (b W,W) ^ 2) ≤ C * |p.1| ^ (2 + 2 * t - t ^ 2) := by
      rw [hboundary] at hbV
      exact hbV.trans (mul_le_mul_of_nonneg_right hCB' (by positivity))
    have hbU' : (∫ s in p.1..b V, |s| ^ (c ^ 2) * eU (s,a s) ^ 2) ≤ C * |p.1| ^ (3 + c ^ 2 - 2 * alphaC c) := by
      rw [← hpowU] at hbU
      exact hbU.trans (mul_le_mul_of_nonneg_right hCB' (by positivity))
    have HQ₁ := mul_le_mul_of_nonneg_left HQuadratic.1 hκ
    have HQ₂ := mul_le_mul_of_nonneg_left HQuadratic.2.1 (show 0 ≤ 2 * m by positivity)
    have HQ₁' : κ * B (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) ≤
        C * |p.1| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) := by
      have H := mul_le_mul_of_nonneg_right hCQκ
        (Real.rpow_nonneg (abs_nonneg p.1) ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2))
      exact HQ₁.trans (by convert H using 1 <;> ring)
    have HQ₂' : 2 * m * B (fun q => |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * |eU q * eV q|) ≤
        C * |p.1| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2) := by
      have H := mul_le_mul_of_nonneg_right hCQm
        (Real.rpow_nonneg (abs_nonneg p.1) ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2))
      exact HQ₂.trans (by convert H using 1 <;> ring)
    have HCross' : B (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) ≤
        C * |p.1| ^ ((δ₁ + δ₂ + c ^ 2 + 1 - alphaC c) / 2) :=
      HCross.trans (mul_le_mul_of_nonneg_right hCI' (by positivity))
    have HE₁ := mul_le_mul_of_nonneg_left HErr.1 (show 0 ≤ 2 * m by positivity)
    have HE₂ := mul_le_mul_of_nonneg_left HErr.2 (show 0 ≤ 2 * m by positivity)
    have HE₁' := mul_le_mul_of_nonneg_right hCE' (show 0 ≤
      |p.1| ^ (δ₁ / 2 + 1 + (4 * m - 1) / (8 * m ^ 2)) + |p.1| ^ (δ₁ + c ^ 2 + 1) +
      |p.1| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) +
      |p.1| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) +
      |p.1| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2) by positivity)
    have HE₂' := mul_le_mul_of_nonneg_right hCE' (show 0 ≤
      |p.1| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) +
      |p.1| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) +
      |p.1| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) + |p.1| ^ (δ₂ + 3 - alphaC c + c ^ 2) +
      |p.1| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) by positivity)
    change 2 * m * B (fun q => |G q * eV q|) ≤ _ at HE₁
    change 2 * m * B (fun q => |q.1| ^ (c ^ 2) * |G q * eU q|) ≤ _ at HE₂
    have HEV := HE₁.trans (by convert HE₁' using 1 <;> ring)
    have HEU := HE₂.trans (by convert HE₂' using 1 <;> ring)
    rw [hfirst] at HEV
    have hfirst' : δ₁ / 2 + 1 + (t - t ^ 2 / 2) = δ₁ / 2 + 1 + t - t ^ 2 / 2 := by ring
    rw [hfirst'] at HEV
    have Hsmall := HN |p.1| hx hxN
    rw [← hα] at Hsmall
    constructor
    · have H := HI.1
      change (∫ W in a p.1..V, eV (p.1,W) ^ 2) + B (fun q => |q.1|⁻¹ * eV q ^ 2) ≤
        (∫ W in a p.1..V, eV (b W,W) ^ 2) +
        κ * B (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) +
        2 * m * B (fun q => |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * |eU q * eV q|) +
        2 * m * B (fun q => |G q * eV q|) at H
      change (∫ W in a p.1..V, eV (p.1,W) ^ 2) + B (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ (1 / 2) * |p.1| ^ δ₁
      dsimp only [t,δ₁,δ₂] at hbV' HQ₁' HQ₂' HEV ⊢
      nlinarith only [H,hbV',HQ₁',HQ₂',HEV,Hsmall.1]
    · have H := HI.2
      change (∫ s in p.1..b V, |s| ^ (c ^ 2) * eU (s,V) ^ 2) ≤
        (∫ s in p.1..b V, |s| ^ (c ^ 2) * eU (s,a s) ^ 2) +
        B (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) +
        2 * m * B (fun q => |q.1| ^ (c ^ 2) * |G q * eU q|) at H
      have hexp : δ₂ + 3 - alphaC c + c ^ 2 = δ₂ + c ^ 2 + 3 - alphaC c := by ring
      rw [hexp] at HEU
      change (∫ s in p.1..b V, |s| ^ (c ^ 2) * eU (s,V) ^ 2) ≤ (1 / 2) * |p.1| ^ δ₂
      dsimp only [δ₁,δ₂] at HCross' HEU ⊢
      nlinarith only [H,hbU',HCross',HEU,Hsmall.2]
  · have hv : vCurve c Λ p.1 = p.2 := le_antisymm hp.1.2.2.1 (le_of_not_gt hwidth)
    have haV : a p.1 = V := congrArg (l94VChart m) hv
    have hbV : b V = p.1 := by
      dsimp only [b,V]
      rw [(l94Audit_chartInverse hm).2.2.1 p.2 hp.1.2.2.2,← hv,
        Riid288.uCurve_vCurve (show 0 < c ^ 2 by linarith) hΛ hp.1.2.1]
    rw [haV,hbV,intervalIntegral.integral_same,intervalIntegral.integral_same,zero_add]
    constructor
    · positivity
    · simpa only [intervalIntegral.integral_same] using
        (mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (Real.rpow_nonneg (abs_nonneg p.1) δ₂))

end CriticalCollapse.NonColl
