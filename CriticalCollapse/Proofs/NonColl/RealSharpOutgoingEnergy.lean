module

public import CriticalCollapse.Proofs.NonColl.RealSharpOutgoingError
public import CriticalCollapse.Proofs.NonColl.RealEnergyInequalities
public import CriticalCollapse.Proofs.NonColl.RealBoundaryFlux
public import CriticalCollapse.Proofs.NonColl.RealEnergyQuadraticRows

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300

/-- The reviewed stronger outgoing energy decay for the actual real
solution. Row 3 keeps the actual energy under its square root, and Young
absorption gives the full forcing-scale exponent. -/
theorem l94Audit_realSharpOutgoingEnergy {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    let δ₁ := l94Delta1 (1 - c ^ 2)
    let δ₂ := l94Delta2 (1 - c ^ 2)
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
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
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤
          C * |p.1| ^ (2 + (4 * m - 1) / (4 * m ^ 2))) := by
  intro m δ₁ δ₂
  let t := 1 - c ^ 2
  have ht : 0 < t := sub_pos.mpr hc1
  have ht4 : t ≤ 1 / 4 := by dsimp [t]; linarith
  have hm : 0 < m := (l94Audit_sourceParameters hc hc1).2.1
  have hα : alphaC c = l94Alpha t := by dsimp [l94Alpha,l94Q,alphaC,t]; ring
  have hq : l94Q t = c ^ 2 := by dsimp [l94Q,t]; ring
  let P := 3 + c ^ 2 - alphaC c
  have hP : P = 2 + 2 * t - t ^ 2 := by
    dsimp only [P]
    rw [hα]
    dsimp [l94Alpha,l94Q,t]
    ring
  have hP' : 2 + (4 * m - 1) / (4 * m ^ 2) = P := by
    rw [hP]
    dsimp only [m,t]
    field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
    ring
  let κ := m * (4 : ℝ) ^ (-2 * c ^ 2) * |Λ| / (c ^ 2 + 2)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  obtain ⟨UE,hUE,CE,hCE,HE⟩ := l94Audit_realSharpOutgoingError hc hc1 hΛ A hA
  obtain ⟨UB,hUB,CB,hCB,HB⟩ := l94Audit_realBoundaryFlux hc hc1 hΛ A hA
  obtain ⟨UW,hUW,HW⟩ := l94Audit_realBootstrapWave hc hc1 hΛ A hA
  obtain ⟨CQ,hCQ,HQ⟩ := l94Audit_realEnergyQuadraticRows hc hc1 hΛ
  let C := CB + κ * CQ + 2 * m * CQ + 2 * m * CE
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨U,hU,Hcut⟩ := RiiOwnerA.common_positive_cutoff [1,UE,UB,UW] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact one_pos | assumption)
  refine ⟨U,hU,2 * C + C ^ 2,by positivity,?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hData hBoot θC φC φa w ψ a b hEnergy p hp V S
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1,Hcut UE (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,Hcut UB (by simp)],huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨by linarith [huIn.1,Hcut UW (by simp)],huIn.2⟩
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1,huIn.1,Hcut 1 (by simp)]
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
    have HErr := HE uIn huE Ω2 r φ uTilde vTilde hTilde hSol hData hBoot hEnergy p hp hwidth
    obtain ⟨_,hbV,_,_,_⟩ := HB uIn huB Ω2 r φ uTilde vTilde hTilde hSol hData p hp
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
    let X := |p.1|
    let J := B (fun q => |q.1|⁻¹ * eV q ^ 2)
    let F := ∫ W in a p.1..V, eV (p.1,W) ^ 2
    have hJ : 0 ≤ J := by
      apply intervalIntegral.integral_nonneg hGeom.1
      intro s hs
      exact intervalIntegral.integral_nonneg (hGeom.2.2.2.1 s hs).2.1 (fun W _ => by positivity)
    have hF : 0 ≤ F := hflux0
    have hp₁ : P ≤ (δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2 := by
      have H := l94Margins_strongerA1 ht ht4 0 (by decide)
      change 2 + 2 * t - t ^ 2 < (l94Delta1 t + l94Delta2 t + l94Q t + 5 - l94Alpha t) / 2 at H
      rw [← hP,hq,← hα] at H
      exact H.le
    have hp₂ : P ≤ (δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2 := by
      have H := l94Margins_strongerA1 ht ht4 1 (by decide)
      change 2 + 2 * t - t ^ 2 < (l94Delta1 t + l94Delta2 t + l94Q t + 1 + l94Alpha t) / 2 at H
      rw [← hP,hq,← hα] at H
      exact H.le
    have pow₁ := Real.rpow_le_rpow_of_exponent_ge hx hx1 hp₁
    have pow₂ := Real.rpow_le_rpow_of_exponent_ge hx hx1 hp₂
    have Hquad₁ := HQuadratic.1.trans (mul_le_mul_of_nonneg_left pow₁ hCQ.le)
    have Hquad₂ := HQuadratic.2.1.trans (mul_le_mul_of_nonneg_left pow₂ hCQ.le)
    rw [hP'] at hbV
    have H := HI.1
    change F + J ≤ (∫ W in a p.1..V, eV (b W,W) ^ 2) +
      κ * B (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) +
      2 * m * B (fun q => |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * |eU q * eV q|) +
      2 * m * B (fun q => |G q * eV q|) at H
    change B (fun q => |G q * eV q|) ≤ CE * (X ^ P + X ^ (P / 2) * Real.sqrt J) at HErr
    have HM₁ := mul_le_mul_of_nonneg_left Hquad₁ hκ
    have HM₂ := mul_le_mul_of_nonneg_left Hquad₂ (show 0 ≤ 2 * m by positivity)
    have HM₃ := mul_le_mul_of_nonneg_left HErr (show 0 ≤ 2 * m by positivity)
    have hCE' : 2 * m * CE ≤ C := by
      dsimp only [C]
      linarith only [hCB,mul_nonneg hκ hCQ.le,show 0 ≤ 2*m*CQ by positivity]
    have hroot := Real.sqrt_le_sqrt (show J ≤ F + J by linarith only [hF])
    have hprod : 2 * m * CE * X ^ (P / 2) * Real.sqrt J ≤
        C * X ^ (P / 2) * Real.sqrt (F + J) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right hCE' (Real.rpow_nonneg hx.le _)) hroot
        (Real.sqrt_nonneg _) (by positivity)
    have Htotal : F + J ≤ C * X ^ P + C * X ^ (P / 2) * Real.sqrt (F + J) := by
      dsimp only [C] at hprod ⊢
      nlinarith only [H,hbV,HM₁,HM₂,HM₃,hprod]
    have Habs := l94Margins_absorb (add_nonneg hF hJ) Htotal
    rw [hP']
    have hsquare : (C * X ^ (P / 2)) ^ 2 = C ^ 2 * X ^ P := by
      rw [mul_pow, sq (X ^ (P / 2)), ← Real.rpow_add hx, add_halves]
    rw [hsquare] at Habs
    exact Habs.trans_eq (by ring)
  · have hv : vCurve c Λ p.1 = p.2 := le_antisymm hp.1.2.2.1 (le_of_not_gt hwidth)
    have haV : a p.1 = V := congrArg (l94VChart m) hv
    have hbV : b V = p.1 := by
      dsimp only [b,V]
      rw [(l94Audit_chartInverse hm).2.2.1 p.2 hp.1.2.2.2,← hv,
        Riid288.uCurve_vCurve (show 0 < c ^ 2 by linarith) hΛ hp.1.2.1]
    rw [haV,hbV,intervalIntegral.integral_same,intervalIntegral.integral_same,zero_add]
    positivity

end CriticalCollapse.NonColl
