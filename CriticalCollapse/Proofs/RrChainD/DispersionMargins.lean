module

public import CriticalCollapse.Proofs.RrChainA.SourceComparisons
public import CriticalCollapse.Proofs.RrChainD.GChartSolution

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294 GammaCe RrChainA

/-- STRIP2-CLOSE §§2.1 and 4.1. A relative error of one quarter
implies the half-sized logarithmic error needed for the bulk coefficients. -/
theorem strip2G_smallLogRatio {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : |x-y| ≤ y/4) :
    |Real.log (x/y)| ≤ 1/2 := by
  have hdiff := abs_le.mp h
  have hlo : (3/4 : ℝ) ≤ x/y := (le_div_iff₀ hy).mpr (by linarith only [hdiff.1])
  have hhi : x/y ≤ (5/4 : ℝ) := (div_le_iff₀ hy).mpr (by linarith only [hdiff.2])
  have he : (3/2 : ℝ) ≤ Real.exp (1/2) := by
    linarith only [Real.add_one_le_exp (1/2 : ℝ)]
  have hmin : Real.exp (-(1/2 : ℝ)) ≤ x/y := by
    rw [Real.exp_neg]
    exact ((inv_anti₀ (by norm_num : (0 : ℝ) < 3/2) he).trans (by norm_num)).trans hlo
  have hmax : x/y ≤ Real.exp (1/2) := hhi.trans ((by norm_num : (5/4 : ℝ) ≤ 3/2).trans he)
  apply abs_le.mpr
  refine ⟨?_,?_⟩
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hmin
  · simpa only [Real.log_exp] using Real.log_le_log (div_pos hx hy) hmax

/-- STRIP2-CLOSE §§2.1 and 4.1, source L.2675–2677. The geometric
dispersion rows give the half-sized logarithmic margins on the literal
strip. The approximate lower bounds come from the complete landed
RR-65-1 theorem. The new cone cutoff precedes all perturbed fields. -/
theorem strip2G_actualDispersionMargins {n : ℕ} {c Λ eta C : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (heta : 0 < 2-c^2*(c^2+1)-eta) (hC : 0 < C) :
    ∃ U > 0, U ≤ 1 ∧ ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps ≤ 1/16 → uIn < uEps eps →
      ∀ V0 ≥ (0 : ℝ),
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let vE := epsilonVSeam n c Λ eps
      let t := uEps eps
      let G := strip2 uIn t vE
      let a := (cEps c eps)^2
      let m := (2*(n : ℝ)-1)*(1-eps)^2
      let gEnd := fun V => E.OmegaEpsSq (t,V)/partialV E.domainEps E.radiusEps (t,V)
      let vaEnd := fun V => partialV E.domain E.radius (t,V)
      let ga := stripGammaA Λ a t gEnd
      let va := stripDvRA Λ a t gEnd vaEnd
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.radius (t,V) = D.radius (Eiib299.chartW n (t,V))) →
      (∀ V ∈ Icc vE 0, V < 0 →
        E.OmegaSq (t,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,V))) →
      G ⊆ E.domainEps →
      (∀ p ∈ G,
        let dr := partialV G E.radiusEps p
        let gamma := E.OmegaEpsSq p/dr
        let Q := |p.1|^(a+2)+|p.2|^m
        let tol := C*|p.1|^(2-c^2*(c^2+1)-eta)*Q
        0 < dr ∧
        abs (|p.1|^a/gamma-stripInvGammaWeight Λ a t gEnd p) ≤ tol ∧
        |dr-va p| ≤ tol) →
      ∀ p ∈ G,
        0 < partialV E.domainEps E.radiusEps p ∧
        |Real.log ((E.OmegaEpsSq p/partialV E.domainEps E.radiusEps p)/ga p)| ≤ 1/2 ∧
        |Real.log (partialV E.domainEps E.radiusEps p/va p)| ≤ 1/2 := by
  obtain ⟨U0,hU0,B,hB,hApprox⟩ := rr651_sourceComparisons n hn Λ hΛ
  let z := 2-c^2*(c^2+1)-eta
  let b := (4*B*C)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  let U := min U0 (min 1 (b^(1/z)))
  refine ⟨U,lt_min hU0 (lt_min one_pos (Real.rpow_pos_of_pos hb _)),
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro uIn huIn eps he he16 hu V0 hV0 D E S vE t G a m gEnd vaEnd ga va
    hD hCenter hR hO hcover hGeom p hp
  have hu0 : uIn ∈ Ico (-U0) 0 :=
    ⟨(neg_le_neg (min_le_left U0 _)).trans huIn.1,huIn.2⟩
  have hVC : vE < 0 := (rrP_actualVSeamUnit D E he).1
  have hDeriv := Model2.partialV_subset hcover (strip2_uniqueDiffOn hu hVC) hp
    (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) p (hcover hp))
  obtain ⟨hDr,hGamma,hRadius⟩ := hGeom p hp
  rw [hDeriv] at hDr hGamma hRadius
  let dr := partialV E.domainEps E.radiusEps p
  let gamma := E.OmegaEpsSq p/dr
  let X := |p.1|^a
  let Q := |p.1|^(a+2)+|p.2|^m
  have hpNeg : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he)
  have hp0 := abs_pos.mpr hpNeg.ne
  have hX : 0 < X := Real.rpow_pos_of_pos hp0 _
  have hQ : 0 < Q :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp0 _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hγ : 0 < gamma := div_pos (E.solutionEps.2.2.2.2.2.1 p (hcover hp)) hDr
  have hU : |p.1| ≤ U := by rw [abs_of_neg hpNeg]; linarith only [hp.1,huIn.1]
  have hpower : |p.1|^z ≤ b := by
    calc
      _ ≤ (b^(1/z))^z := Real.rpow_le_rpow hp0.le
        (hU.trans ((min_le_right U0 _).trans (min_le_right (1 : ℝ) _))) heta.le
      _ = b := by rw [← Real.rpow_mul hb.le,one_div_mul_cancel heta.ne',Real.rpow_one]
  have hSmall : C*|p.1|^z ≤ B⁻¹/4 := by
    calc
      _ ≤ C*b := mul_le_mul_of_nonneg_left hpower hC.le
      _ = B⁻¹/4 := by dsimp [b]; field_simp
  obtain ⟨hGa,_,hVa,_,_,_,_,_⟩ :=
    (hApprox c eps uIn V0 hc he he16 hu0 hu.le hV0 D E hD hCenter hR hO).2.2 p hp
  change B⁻¹*Q ≤ X/ga p at hGa
  change B⁻¹*Q ≤ va p at hVa
  have hgA : 0 < ga p := by
    rcases div_pos_iff.mp ((mul_pos (inv_pos.mpr hB) hQ).trans_le hGa) with h | h
    · exact h.2
    · exact False.elim (hX.not_gt h.1)
  have hvA := (mul_pos (inv_pos.mpr hB) hQ).trans_le hVa
  have hGInv : X/ga p = stripInvGammaWeight Λ a t gEnd p :=
    div_div_cancel₀ hX.ne'
  have bound {Y : ℝ} (hY : B⁻¹*Q ≤ Y) : C*|p.1|^z*Q ≤ Y/4 := by
    calc
      _ ≤ (B⁻¹/4)*Q := mul_le_mul_of_nonneg_right hSmall hQ.le
      _ = (B⁻¹*Q)/4 := by ring
      _ ≤ Y/4 := div_le_div_of_nonneg_right hY (by norm_num)
  change |X/gamma-stripInvGammaWeight Λ a t gEnd p| ≤ C*|p.1|^z*Q at hGamma
  rw [← hGInv] at hGamma
  have hlog := strip2G_smallLogRatio (div_pos hX hγ) (div_pos hX hgA)
    (hGamma.trans (bound hGa))
  have hInvLog : Real.log ((X/gamma)/(X/ga p)) = -Real.log (gamma/ga p) := by
    rw [Real.log_div (div_pos hX hγ).ne' (div_pos hX hgA).ne',
      Real.log_div hX.ne' hγ.ne',Real.log_div hX.ne' hgA.ne',
      Real.log_div hγ.ne' hgA.ne']
    ring
  rw [hInvLog,abs_neg] at hlog
  exact ⟨hDr,hlog,strip2G_smallLogRatio hDr hvA (hRadius.trans (bound hVa))⟩

end CriticalCollapse.RrChainD
