module

public import CriticalCollapse.Proofs.Prio12.FirstStripClosedIntegratedLapse
public import CriticalCollapse.Proofs.Prio12.FirstStripClosedLapseImprovement
public import CriticalCollapse.Proofs.Prio12.FirstStripJPointwise

@[expose] public section

namespace CriticalCollapse.Prio12
open Set MeasureTheory DoubleNull Riixi300

/-- RR-64-B1 (RR-64-B §3.3, L.1582–1606). On one covered
closed first-strip past, derive the improved gamma estimates from
matching-curve data, preliminary coefficient bounds and the physical
scalar bulk. The real index can vary after the cutoff and coefficient
are chosen. -/
theorem rr64b1_closedLapseFromBulk {n : ℕ} (hn : 4 ≤ n)
    {Λ A CP B Cφ Kmax : ℝ} (hΛ : Λ < 0)
    (hA : 0 < A) (hCP : 0 < CP) (hB : 0 ≤ B) (hCφ : 0 ≤ Cφ) :
    ∃ U > 0, ∃ C > 0,
    ∀ {c uIn u₀ v₀ : ℝ}, 3/4 ≤ c^2 → c^2 ≤ 1-1/(2*(n:ℝ)) →
    Riid288.curveK c Λ ≤ Kmax →
    -U ≤ uIn → (u₀,v₀) ∈ regionII c Λ uIn → u₀ < uCurve c Λ v₀ →
    ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      let E := regionIIBootXi c Λ uIn u₀ v₀
      let a := c^2
      let β := 2-alphaC c
      let γ := Model2.renormLapse D Ω r
      let θ := Model2.renormDvPhi D r φ
      E ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ p ∈ E, 0 < r p ∧ 0 < partialV D r p) →
      (∀ p ∈ E, |r p-|p.1|/2| ≤ CP*|p.1|^(a+2) ∧
        γ p ≤ CP*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        Ω p ≤ B*|p.1|^a*|p.2|^(-a)) →
      (∀ p ∈ E, let z := (p.1,vCurve c Λ p.1)
        abs (θ z^2*partialV D r z-a / |z.2|) ≤ A*(|p.1|^β*|z.2|^(-1:ℝ)) ∧
        |Real.log (γ z/(4*|Λ|⁻¹*|p.1|^(-alphaC c)))| ≤ A*|p.1|^β ∧
        |r z-(z.2-p.1)/2| ≤ A*|p.1|^3) →
      (∀ p ∈ E, (∫ t in p.1..uCurve c Λ p.2, ∫ y in vCurve c Λ t..p.2,
        |partialU D φ (t,y)*partialV D φ (t,y)|) ≤ Cφ*|p.1|^β) →
      ∀ p ∈ E, |γ p/gammaA c Λ p-1| ≤ C*|p.1|^β ∧
        |γ p/gammaA c Λ p-1| ≤ (1/2)*|p.1|^(β/2) := by
  obtain ⟨CI,hCI,HI⟩ := rr64b1_realJPointwise (Kmax := Kmax) hΛ hA hCP
  let CJ := CI*((n:ℝ)+B*(2*(n:ℝ))*max 1 Kmax+Cφ)
  have hCJ : 0 ≤ CJ := by dsimp [CJ]; positivity
  obtain ⟨Uγ,hUγ,C,hC,Hγ⟩ := rr64b1_closedLapseImprovement hn hΛ hA.le hCJ
  let δ := min 1 (1/(4*A))
  let U := min Uγ (δ^(n:ℝ))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hU1 : U ≤ 1 := (min_le_right _ _).trans (Real.rpow_le_one hδ.le hδ1 hn0.le)
  refine ⟨U,lt_min hUγ (Real.rpow_pos_of_pos hδ _),C,hC,?_⟩
  intro c uIn u₀ v₀ hc hcMax hK hU hCorner hWide D Ω r φ E a β γ θ
    hSub hSol hPos hCoeff hCurve hBulk
  have ha : 0 < c^2 := by linarith only [hc]
  have ha1 : c^2 < 1 := hcMax.trans_lt (sub_lt_self _ (by positivity))
  have hβ : (n:ℝ)⁻¹ ≤ β := by
    have hgap : (2*(n:ℝ))⁻¹ ≤ 1-c^2 := by
      simpa only [one_div] using (show 1/(2*(n:ℝ)) ≤ 1-c^2 by linarith only [hcMax])
    have hnEq : (n:ℝ)⁻¹ = 2*(2*(n:ℝ))⁻¹ := by field_simp
    rw [hnEq]
    dsimp [β,alphaC]
    nlinarith only [hgap,mul_nonneg (sub_nonneg.mpr ha1.le) ha.le]
  have hAbs {p : ℝ × ℝ} (hp : p ∈ E) : |p.1| ≤ U := by
    rw [abs_of_neg hp.1.2.1]
    exact neg_le.mp (hU.trans hp.1.1)
  have hSmall {p : ℝ × ℝ} (hp : p ∈ E) : A*|p.1|^β ≤ 1/4 := by
    have hx := abs_pos.mpr hp.1.2.1.ne
    have hPow : |p.1|^β ≤ δ := calc
      _ ≤ |p.1|^((n:ℝ)⁻¹) := Real.rpow_le_rpow_of_exponent_ge hx ((hAbs hp).trans hU1) hβ
      _ ≤ (δ^(n:ℝ))^((n:ℝ)⁻¹) := Real.rpow_le_rpow hx.le
        ((hAbs hp).trans (min_le_right _ _)) (by positivity)
      _ = δ := by rw [← Real.rpow_mul hδ.le,mul_inv_cancel₀ hn0.ne',Real.rpow_one]
    calc
      _ ≤ A*(1/(4*A)) := mul_le_mul_of_nonneg_left (hPow.trans (min_le_right _ _)) hA.le
      _ = _ := by field_simp
  have hr : ∀ p ∈ E, 0 < r p := fun p hp => (hPos p hp).1
  have hrv : ∀ p ∈ E, 0 < partialV D r p := fun p hp => (hPos p hp).2
  obtain ⟨hIC,hI⟩ := HI hc ha1 hK hCorner hWide hSub hSol hr hrv
    (fun p hp => ⟨(hAbs hp).trans hU1,hSmall hp,(hCoeff p hp).1,(hCoeff p hp).2.1⟩) hCurve
  let ξ := fun p : ℝ × ℝ => γ p / γ (p.1,vCurve c Λ p.1)
  let I := fun p : ℝ × ℝ => (ξ p-1)*|p.1|^(1-alphaC c) -
    (c^2+alphaC c)/|p.1| - partialU E (fun q => Real.log (ξ q)) p
  let S := fun p => |partialU D φ p * partialV D φ p|
  have hSC : ContinuousOn S E :=
    (((contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mul
      (contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn).abs).mono hSub
  have hΩC := hSol.2.2.1.continuousOn.mono hSub
  have hPoint {p : ℝ × ℝ} (hp : p ∈ E) :
      |I p| ≤ CI*(|p.1|^(1-alphaC c) +
        ∫ y in vCurve c Λ p.1..p.2, (Ω (p.1,y)+S (p.1,y))) := by
    refine (hI p hp).trans_eq ?_
    congr 2
    apply intervalIntegral.integral_congr
    intro y hy
    have hle : vCurve c Λ p.1 ≤ p.2 := hp.1.2.2.1
    rw [uIcc_of_le hle] at hy
    have hcN := sq_pos_iff.mp ha
    have hpu := (xi_vCurve_le_iff_le_uCurve hcN hΛ hp.1.2.1 hp.1.2.2.2).1 hle
    have hyE := mem_regionIIBootXi_of_segment hcN hΛ hCorner.2.2.2 hp ⟨le_rfl,hpu⟩ hy
    change γ (p.1,y)*partialV D r (p.1,y)+S (p.1,y) = Ω (p.1,y)+S (p.1,y)
    rw [add_left_inj]
    exact div_mul_cancel₀ _ (hrv _ hyE).ne'
  have hJ : ∀ p ∈ E, |∫ t in uCurve c Λ p.2..p.1, -I (t,p.2)| ≤ CJ*|p.1|^β := by
    intro p hp
    exact rr64b1_closedIntegratedLapse hn hc hcMax hΛ hCorner hCI.le hB hK
      hIC hΩC hSC (fun q hq => (hCoeff q hq).2.2) (fun q hq => hPoint hq)
      p hp ((hAbs hp).trans hU1) (hBulk p hp)
  have hUC : -Uγ ≤ uIn := (neg_le_neg (min_le_left _ _)).trans hU
  exact Hγ hc hcMax hUC hCorner hWide hSub hSol hr hrv
    (fun p hp => by simpa only [RiiX2.curveGamma,div_eq_mul_inv] using (hCurve p hp).2.1) hJ

end CriticalCollapse.Prio12
