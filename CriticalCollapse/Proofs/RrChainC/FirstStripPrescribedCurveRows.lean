module

public import CriticalCollapse.Proofs.Prio12.FirstStripCurveScalar
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set B0 B0x287 Elem NCData Rrx294

/-- RR-64-A, RR-64A-CLOSE §2.1. The radius, scalar and logarithmic
lapse rows on the matching curve hold simultaneously for the same
prescribed Region I development in the original chart. -/
theorem rr64A_prescribedPhysicalCurveRows {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let d := cEps (b0c n) eps
      let β := 2-alphaC d
      let I := regionIEps uIn t (b0c n) Λ eps
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ I Ω r φ → HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        ∀ u ∈ Icc uIn t,
          let z := (u,vCurve d Λ u)
          z ∈ I ∧ 0 ≤ r z ∧ |r z-(|u|-|z.2|)/2| ≤ C*|u|^3 ∧
          |partialU I r z+1/2| ≤ C*|u|^2 ∧ |partialV I r z-1/2| ≤ C*|u|^β ∧
          |partialV I φ z-GarfExact.phiV d z| ≤ C*|u|^(1-alphaC d) ∧
          |Real.log (Ω z/partialV I r z) -
            (Real.log 2-2*d^2*Real.log (4*Real.sqrt (|z.2|/|u|)))| ≤ C*|u|^β := by
  obtain ⟨UR,hUR,eR,heR,CR,hCR,B,hB,HR⟩ :=
    Prio12.rr64A_curveRadiusGammaOfStandingBackground hn hΛ
  obtain ⟨UP,hUP,eP,heP,CP,hCP,HP⟩ :=
    Prio12.rr64A_curveScalarDerivativesOfStandingBackground hn hΛ
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min UR (min UP UO)
  let e := min eR (min eP (1/16))
  let C := max CR (max CP B)
  refine ⟨U,lt_min hUR (lt_min hUP hUO.1),e,lt_min heR (lt_min heP (by norm_num)),
    C,hCR.trans_le (le_max_left _ _),?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t d β I Ω r φ hS hCI hTrace u hu'
  have hu'cut (T : ℝ) (h : U ≤ T) : uIn ∈ Ico (-T) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he'cut (E : ℝ) (h : e ≤ E) : eps ∈ Ioo (0:ℝ) (min E (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min h le_rfl)⟩
  have hER := he'cut eR (min_le_left _ _)
  have hEP := he'cut eP ((min_le_right _ _).trans (min_le_left _ _))
  have hEO := he'cut (1/16) ((min_le_right _ _).trans (min_le_right _ _))
  have hc := b0c_sq_eq n hn
  obtain ⟨_,hWide,_⟩ := HO (b0c n) hc uIn
    (hu'cut UO ((min_le_right _ _).trans (min_le_right _ _))) eps hEO
  obtain ⟨hR,hRU,hRV,_,_,hLog,_,_⟩ := HR uIn (hu'cut UR (min_le_left _ _))
    V0 hV0 Ωb rb φb hSb hCb eps hER Ω r φ hS hCI hTrace u hu'
  obtain ⟨_,hPhi⟩ := HP uIn (hu'cut UP ((min_le_right _ _).trans (min_le_left _ _)))
    V0 hV0 Ωb rb φb hSb hCb eps hEP Ω r φ hS hCI hTrace u hu'
  have hCurve : vCurve d Λ u = vCurveEps (b0c n) Λ eps u :=
    (congrFun (Eps290.vCurveEps_eq_vCurve (b0c n) Λ eps) u).symm
  let z := (u,vCurveEps (b0c n) Λ eps u)
  have hz : z ∈ I := ⟨hu'.1,hu'.2,(hWide u hu').le,le_rfl⟩
  have hCR' : CR ≤ C := le_max_left _ _
  have hCP' : CP ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hB' : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  dsimp only
  rw [hCurve]
  exact ⟨hz,(hCI.1 z hz).1,hR.trans (mul_le_mul_of_nonneg_right hCR' (by positivity)),
    hRU.trans (mul_le_mul_of_nonneg_right hCR' (by positivity)),
    hRV.trans (mul_le_mul_of_nonneg_right hCR' (by positivity)),
    hPhi.trans (mul_le_mul_of_nonneg_right hCP' (by positivity)),
    hLog.trans (mul_le_mul_of_nonneg_right hB' (by positivity))⟩

end CriticalCollapse.RrChainC
