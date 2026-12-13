module

public import CriticalCollapse.Proofs.Prio12.FirstStripTestPastRadius
public import CriticalCollapse.Proofs.Prio12.FirstStripClosedLapseFromBulk

@[expose] public section
namespace CriticalCollapse.Prio12
open Set Geom NCData Elem Rrx294 Riixi300 RrChainC

/-- RR-64-B1, L.1582–1606. On each covered backward-past test set,
the weak geometric sublevels and the physical scalar bulk imply the
strong relative lapse bound at points strictly above the matching
curve. The matching-curve initialization is a separate boundary
step. The constants are uniform in the real perturbed index. -/
theorem rr64b1_testPastLapseFromBulk {n : ℕ} (hn : 4 ≤ n) {c Λ A Cφ : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ))) (hΛ : Λ < 0)
    (hA : 0 < A) (hCφ : 0 ≤ Cφ) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioc (0:ℝ) (1/16), ∀ X : ℝ,
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let β := 2-alphaC d
      let S := firstStrip c Λ uIn eps
      ∀ (D Gpast : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      let γ := Model2.renormLapse D Ω r
      let θ := Model2.renormDvPhi D r φ
      IsBPast (kM uIn t X) Gpast → S ⊆ kM uIn t X → Gpast ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn t,
        let z := (u,vCurve d Λ u)
        |r z-(z.2-u)/2| ≤ A*|u|^3 ∧
        |partialU D r z+1/2| ≤ A*|u|^2 ∧
        abs (θ z^2*partialV D r z-a/|z.2|) ≤ A*(|u|^β*|z.2|^(-1:ℝ)) ∧
        |Real.log (γ z/(4*|Λ|⁻¹*|u|^(-alphaC d)))| ≤ A*|u|^β) →
      (∀ p ∈ S ∩ Gpast,
        |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))) →
      (∀ p ∈ S ∩ Gpast,
        (∫ u in p.1..uCurve d Λ p.2, ∫ v in vCurve d Λ u..p.2,
          |partialU D φ (u,v)*partialV D φ (u,v)|) ≤ Cφ*|p.1|^β) →
      ∀ p ∈ S ∩ Gpast, vCurve d Λ p.1 < p.2 →
        |γ p/gammaA d Λ p-1| ≤ C*|p.1|^β ∧
        |γ p/gammaA d Λ p-1| ≤ (1/2)*|p.1|^(β/2) ∧
        |γ p-gammaA d Λ p| ≤ (1/2)*|p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ := by
  obtain ⟨Ug,hUg,M,hM,G,hG,_,_,hGeom⟩ := rr64b1_testPastGeometry n c Λ A hn hc hΛ hA
  obtain ⟨_,_,K,_,hCurveK⟩ := rrP_uniformCurveCoefficient hn hΛ
  obtain ⟨Uγ,hUγ,C,hC,hLapse⟩ := rr64b1_closedLapseFromBulk hn
    (Kmax := K) hΛ hA hM hG.le hCφ
  let σ := min 1 (1/(4*M*C))
  have hσ : 0 < σ := lt_min one_pos (by positivity)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let U := min Ug (min Uγ (σ^(2*(n:ℝ))))
  refine ⟨U,lt_min hUg (lt_min hUγ (Real.rpow_pos_of_pos hσ _)),C,hC,?_⟩
  intro uIn hu eps he X t d a β S D Gpast Ω r φ γ θ hPast hSP hSub hSol hCurve hWeak hBulk p hp hpOff
  have huG : uIn ∈ Ico (-Ug) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huγ : -Uγ ≤ uIn :=
    (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he.2
  have haLo : (3/4:ℝ) ≤ d^2 := hShift.2.2.2.1.le
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le haLo)
  have haHi : d^2 ≤ 1-1/(2*(n:ℝ)) := by
    have h := hShift.2.2.2.2.1
    change d^2 ≤ c^2 at h
    convert h using 1
    rw [hc]
    field_simp
  have ht := uEps_neg he.1
  have hvCap := vCurveEps_neg c Λ eps (uEps eps) hΛ hd ht
  have hpR : p ∈ regionII d Λ uIn :=
    Eps290.regionIIEps_mem_regionII ht hp.1.1 (hp.1.2.trans_lt hvCap)
  have hvc := congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps)
  have hWide : p.1 < uCurve d Λ p.2 := by
    have h := (xi_vCurve_le_iff_le_uCurve hd hΛ hpR.2.1 hpR.2.2.2).mp hpOff.le
    refine lt_of_le_of_ne h fun hEq => ?_
    rw [hEq, Riid288.vCurve_uCurve (sq_pos_of_ne_zero hd) hΛ hpR.2.2.2] at hpOff
    exact (lt_irrefl _) hpOff
  have hEnd : uCurve d Λ p.2 ≤ t := by
    by_contra! h
    change uEps eps < uCurve d Λ p.2 at h
    have h₁ := (xi_vCurve_le_iff_le_uCurve hd hΛ ht hpR.2.2.2).2 h.le
    have h₂ : p.2 ≤ vCurve d Λ t := (hvc t) ▸ hp.1.2
    rw [← h₁.antisymm h₂,Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ ht] at h
    exact (lt_irrefl _) h
  let Q := regionIIBootXi d Λ uIn p.1 p.2
  have hQ (q : ℝ × ℝ) (hq : q ∈ Q) : q ∈ S ∩ Gpast := by
    have hqS : q ∈ S :=
      ⟨⟨hq.1.1,hq.2.2.1.trans hEnd,(hvc q.1).symm ▸ hq.1.2.2.1,hq.1.2.2.2.le⟩,
        hq.2.2.2.trans hp.1.2⟩
    exact ⟨hqS,hPast.2 p hp.2 q (hSP hqS) ⟨hq.2.1,hq.2.2.2⟩⟩
  have hRows := hGeom eps he uIn huG X D Gpast Ω r φ hPast hSP hSub hSol
    (fun u hu => ⟨(hCurve u hu).1,(hCurve u hu).2.1⟩) hWeak
  have hPos (q : ℝ × ℝ) (hq : q ∈ Q) : 0 < r q ∧ 0 < partialV D r q := by
    have hr := hRows q (hQ q hq)
    exact ⟨(div_pos (abs_pos.mpr hq.1.2.1.ne) (by norm_num)).trans_le hr.2.1,hr.1.1⟩
  have hRel := hLapse haLo haHi (hCurveK c eps hc he.1.le he.2).2 huγ hpR hWide
    (fun q hq => hSub (hQ q hq).2) hSol hPos
    (fun q hq => (hRows q (hQ q hq)).1.2)
    (fun q hq => by
      obtain ⟨hr,_,hθ,hγ⟩ := hCurve q.1 ⟨(hQ q hq).1.1.1,(hQ q hq).1.1.2.1⟩
      exact ⟨hθ,hγ,hr⟩)
    (fun q hq => hBulk q (hQ q hq)) p ⟨hpR,le_rfl,hWide.le,le_rfl⟩
  have hGap : (2*(n:ℝ))⁻¹ ≤ 1-a := by
    simpa only [one_div] using
      (show 1/(2*(n:ℝ)) ≤ 1-a by linarith only [haHi])
  have hβ : (2*(n:ℝ))⁻¹ ≤ β/2 := by
    have ha1 : a ≤ 1 := by linarith only [hGap, inv_nonneg.mpr (show 0 ≤ 2*(n:ℝ) by positivity)]
    change _ ≤ (2-a*(a+1))/2
    nlinarith only [hGap,mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg d)]
  have hx : 0 < |p.1| := abs_pos.mpr hpR.2.1.ne
  have hxU : |p.1| ≤ U := by
    rw [abs_of_neg hpR.2.1]
    exact neg_le.mp (hu.1.trans hpR.1)
  have hxσ := hxU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx1 := hxσ.trans (Real.rpow_le_one hσ.le (min_le_left _ _) (by positivity))
  have hPow : |p.1|^(β/2) ≤ σ := calc
    _ ≤ |p.1|^((2*(n:ℝ))⁻¹) := Real.rpow_le_rpow_of_exponent_ge hx hx1 hβ
    _ ≤ (σ^(2*(n:ℝ)))^((2*(n:ℝ))⁻¹) := Real.rpow_le_rpow hx.le hxσ (by positivity)
    _ = σ := by rw [← Real.rpow_mul hσ.le,mul_inv_cancel₀ (by positivity),Real.rpow_one]
  have hRatio : 1/2 ≤ γ p/gammaA d Λ p := by
    have hLower := (abs_le.mp hRel.2).1
    linarith only [hLower,hPow.trans (min_le_left _ _)]
  have hpQ : p ∈ Q := ⟨hpR,le_rfl,hWide.le,le_rfl⟩
  have hγpos : 0 < γ p := div_pos (hSol.2.2.2.2.2.1 p (hSub hp.2)) (hPos p hpQ).2
  have hApos : 0 < gammaA d Λ p := by
    rcases div_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hRatio) with h | h
    · exact h.2
    · exact (hγpos.not_gt h.1).elim
  let W := (|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹
  have hAupper : gammaA d Λ p ≤ 2*M*W := by
    have h₁ := (le_div_iff₀ hApos).1 hRatio
    have h₂ : γ p ≤ M*W := (hRows p hp).1.2.2.1
    linarith only [h₁,h₂]
  have hAbsorb : (2*M*C)*|p.1|^(β/2) ≤ 1/2 := calc
    _ ≤ (2*M*C)*(1/(4*M*C)) :=
      mul_le_mul_of_nonneg_left (hPow.trans (min_le_right _ _)) (by positivity)
    _ = _ := by field_simp; ring
  have hSplit : |p.1|^β = |p.1|^(β/2)*|p.1|^(β/2) := by
    rw [← Real.rpow_add hx,show β/2+β/2=β by ring]
  refine ⟨hRel.1,hRel.2,?_⟩
  calc
    |γ p-gammaA d Λ p| = |γ p/gammaA d Λ p-1| * gammaA d Λ p := by
      calc
        _ = |(γ p/gammaA d Λ p-1)*gammaA d Λ p| := by
          rw [sub_mul,div_mul_cancel₀ _ hApos.ne',one_mul]
        _ = _ := by rw [abs_mul,abs_of_pos hApos]
    _ ≤ (C*|p.1|^β)*(2*M*W) := mul_le_mul hRel.1 hAupper hApos.le (by positivity)
    _ = ((2*M*C)*|p.1|^(β/2))*(|p.1|^(β/2)*W) := by rw [hSplit]; ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hAbsorb (by positivity : 0 ≤ |p.1|^(β/2)*W)

end CriticalCollapse.Prio12
