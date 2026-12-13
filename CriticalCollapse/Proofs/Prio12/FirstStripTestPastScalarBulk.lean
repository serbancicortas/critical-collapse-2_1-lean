module

public import CriticalCollapse.Proofs.Prio12.FirstStripWeakEnergyInputs
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastScalarBulkBound
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section
namespace CriticalCollapse.Prio12
open Set MeasureTheory NCData Elem Geom EpsChainB Riixi300

/-- RR-64-B1, L.1601. The weak A1 and A2 sublevels on a covered
backward-past test set give the physical scalar-product bulk with the
uniform real-index exponent. The approximation is differentiated on
the covered power image used to define the energy sublevels. -/
theorem rr64b1_testPastScalarBulk {n Λ M : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {c eps uIn : ℝ}, 0 < eps → |uIn| ≤ 1 →
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
      let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
      let v := negativePowerChart b⁻¹
      let VC := fun x : ℝ => -(K*|x|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      ∀ {P D G : Set (ℝ × ℝ)}, S ⊆ P → IsBPast P G → G ⊆ D →
      let B := S ∩ D
      let T := F '' B
      let L := F '' (S ∩ G)
      let Q := fun p : ℝ × ℝ =>
        {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      3/4 ≤ a → a < 1 → 15/4 ≤ m → m ≤ n →
      ∀ {Ω r φ Φ : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 2 Λ D Ω r φ → UniqueDiffOn ℝ B → ContDiffOn ℝ 2 Φ T →
      let ψ := fun q : ℝ × ℝ => φ (q.1,v q.2)-Φ q
      let f := partialU T ψ
      let g := partialV T ψ
      (∀ q ∈ L, |partialU T Φ q| ≤ M*|q.1|⁻¹ ∧
        |partialV T Φ q| ≤ M*(|q.1|^(-(1/2:ℝ))*|q.2|^(m-1))) →
      (∀ p ∈ L,
        (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
          (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^(RiiEps.energyOne m) ∧
        (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ |p.1|^(RiiEps.energyTwo m)) →
      ∀ p ∈ S ∩ G,
        (∫ x in p.1..uCurve d Λ p.2, ∫ y in vCurve d Λ x..p.2,
          |partialU D φ (x,y)*partialV D φ (x,y)|) ≤ C*|p.1|^β := by
  obtain ⟨C,hC,H⟩ := firstStrip_pastScalarBulkBound hn hΛ hM
  refine ⟨C,hC,?_⟩
  intro c eps uIn he hIn t d a b m β K S F v VC uC P D G hSP hPast hGD B T L Q
    ha ha₁ hm hmn Ω r φ Φ hSol hB hΦ ψ f g hGrad hEnergy p hp
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hb := sub_pos.mpr ha₁
  have ht := uEps_neg he
  have hβ := (Riid288.curveC_exponents ha ha₁).2.1
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform hΛ ha ha₁
  have hLT : L ⊆ T := image_mono (inter_subset_inter_right _ hGD)
  let E := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t}
  have hE : F '' S = E := firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  have hLE : L ⊆ E := hE ▸ image_mono inter_subset_left
  have hQL : ∀ q ∈ L, Q q ⊆ L := firstStrip_powerPastStable hΛ he ha ha₁ hPast hSP
  have hpL := mem_image_of_mem F hp
  have hpE := hLE hpL
  have hp₁ : |(F p).1| ≤ 1 := by
    have h₀ := hpE.2.1.trans_lt ht
    have hIn₀ := hpE.1.trans_lt h₀
    rw [abs_of_neg h₀]
    exact (neg_le_neg hpE.1).trans (by simpa only [abs_of_neg hIn₀] using hIn)
  obtain ⟨hA1,hA2⟩ := rr64b1_weakEnergyInputs (f := f) (g := g) ht hK hβ
    hLE hQL hEnergy (F p) hpL
  have hp₂ := firstStrip_negativeOutgoing hΛ he hd p hp.1
  have hVp : v (F p).2 = p.2 := negativePowerChart_inverse hb.ne' hp₂
  have hBulk := H (c := c) (uIn := uIn) he (D := B) (inter_subset_left : B ⊆ S)
    ha ha₁ hm hmn (Model2.isDoubleNullSolution_mono hSol inter_subset_right hB) hΦ (F p) (hLT hpL) hp₁ (fun q hq => hLT (hQL _ hpL hq))
    (fun q hq => hGrad q (hQL _ hpL hq)) hA1 hA2
  change (∫ x in p.1..uCurve d Λ (v (F p).2), ∫ y in vCurveEps c Λ eps x..v (F p).2,
    |partialU B φ (x,y)*partialV B φ (x,y)|) ≤ C*|p.1|^β at hBulk
  rw [hVp,Eps290.vCurveEps_eq_vCurve] at hBulk
  have hp₀ := hp.1.1.2.1.trans_lt ht
  have hvC (x : ℝ) : vCurveEps c Λ eps x = vCurve d Λ x :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) x
  have hpLow : vCurve d Λ p.1 ≤ p.2 := (hvC p.1) ▸ hp.1.1.2.2.1
  have hpEnd := (xi_vCurve_le_iff_le_uCurve hd hΛ hp₀ hp₂).mp hpLow
  have hEnd : uCurve d Λ p.2 ≤ t := by
    by_contra! hh
    have hlo := (xi_vCurve_le_iff_le_uCurve hd hΛ ht hp₂).mpr hh.le
    change vCurve d Λ t ≤ p.2 at hlo
    have hhi : p.2 ≤ vCurve d Λ t := (hvC t) ▸ hp.1.2
    rw [hhi.antisymm hlo,Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ ht] at hh
    exact (lt_irrefl _) hh
  refine le_trans (le_of_eq ?_) hBulk
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hpEnd] at hx
  have hx₀ := hx.2.trans_lt (hEnd.trans_lt ht)
  have hxEnd := (xi_vCurve_le_iff_le_uCurve hd hΛ hx₀ hp₂).mpr hx.2
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hxEnd] at hy
  have hzS : (x,y) ∈ S :=
    ⟨⟨hp.1.1.1.trans hx.1,hx.2.trans hEnd,(hvC x).symm ▸ hy.1,
      (hy.2.trans_lt hp₂).le⟩,hy.2.trans hp.1.2⟩
  have hzB : (x,y) ∈ B :=
    ⟨hzS,hGD (hPast.2 p hp.2 (x,y) (hSP hzS) ⟨hx.1,hy.2⟩)⟩
  have hDiff := hSol.2.2.2.2.1.differentiableOn (by norm_num) (x,y) hzB.2
  change |partialU D φ (x,y)*partialV D φ (x,y)| = |partialU B φ (x,y)*partialV B φ (x,y)|
  rw [Model2.partialU_subset (show B ⊆ D from inter_subset_right) hB hzB hDiff,
    Model2.partialV_subset (show B ⊆ D from inter_subset_right) hB hzB hDiff]

end CriticalCollapse.Prio12
