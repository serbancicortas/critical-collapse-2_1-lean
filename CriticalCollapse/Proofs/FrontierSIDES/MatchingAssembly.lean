module

public import CriticalCollapse.Proofs.FrontierSIDES.ChartSlabs
public import CriticalCollapse.Proofs.FrontierW74.MatchingSlabAgreement
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveSideFibre

@[expose] public section

namespace CriticalCollapse.FrontierSIDES

open Set Elem NCData Rrx294 RrChainB RrChainC GammaCe Geom FrontierW74

/-- Graph node RR-64-B2-SIDES (C23 §§2–3). On the prescribed mixed
development, the open first-strip side and the matching interval from
Region I are restrictions of one smooth corrected slab. -/
theorem rr64b2Sides_matchingFibreInDevelopment {n : ℕ} {Λ c eps uIn b v : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (huIn : uIn ∈ Ico (-(min 1
      (((2:ℝ)^(33/20:ℝ)*curveCoeffEps
        (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ)))) 0)
    (he : eps ∈ Ioc (0:ℝ)
      (min (1/16) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))))
    (hIn : uIn < uEps eps)
    (curve : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    {Dom : Set (ℝ × ℝ)} {Ωp rp φp : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ Dom Ωp rp φp) :
    let t := uEps eps
    let X := epsilonSeam c Λ eps
    let m := firstStripIndex c eps
    let S := firstStrip c Λ uIn eps
    let I := regionIEps uIn t c Λ eps
    let P₀ := kM uIn t X
    let q := 1/(2*m)
    let Q := firstStripPowerV c eps
    let E := conePowerAnomaly curve m
    let F := renormalizedV E (Q X)
    let J := Icc (Q uIn) (Q X)
    let inv := Function.invFunOn F J
    let w := fun p : ℝ × ℝ => (p.1,outgoingPowerInverse m (inv p.2))
    let Ω := fun p => Ωp (w p)/(q*(-(w p).2)^(q-1)*Real.exp (E (inv p.2)))
    let r := rp ∘ w
    let φ := φp ∘ w
    let Z := fun p : ℝ × ℝ => (p.1,F (Q p.2))
    let T := Z '' (S ∩ Prod.snd ⁻¹' (if v < t then Iio t else Ioi t))
    let l := if t < v then t else b
    let V := Q v
    let Jb := Icc (Q l) V
    let Kh := Icc (F (Q l)) (F V)
    let invb := Function.invFunOn F Jb
    let LG := fun x => Real.log ((2*m*|x|^(2*m-1)*curve.OmegaEpsSq
      (b,outgoingPowerInverse m x))*Real.exp (-E x))
    let RG := fun x : ℝ => curve.radiusEps (b,outgoingPowerInverse m x)
    let PG := fun x : ℝ => curve.phiEps (b,outgoingPowerInverse m x)
    P₀ ⊆ Dom → S ⊆ P₀ → 0 < m → X < 0 →
    b ∈ Icc uIn t → vCurveEps c Λ eps b = v → v ≠ t →
    curve.domainEps = I → EqOn curve.OmegaEpsSq Ωp I → EqOn curve.radiusEps rp I →
    EqOn curve.phiEps φp I →
    b ≤ l ∧ l < v ∧ Q l < V ∧ V ≤ Q X ∧ (V ≤ Q t ∨ Q t ≤ Q l) ∧
    ContDiffOn ℝ 3 LG Jb ∧ ContDiffOn ℝ 3 PG Jb ∧
    ∃ D : Set (ℝ × ℝ), IsDoubleNullSolution 3 Λ D Ω r φ ∧ T ⊆ D ∧
      MapsTo (fun y => (b,y)) Kh D ∧
      EqOn (LG ∘ invb) (fun y => Real.log (Ω (b,y))) Kh ∧
      EqOn (RG ∘ invb) (fun y => r (b,y)) Kh ∧ EqOn (PG ∘ invb) (fun y => φ (b,y)) Kh := by
  intro t X m S I P₀ q Q E F J inv w Ω r φ Z T l V Jb Kh invb LG RG PG
    hCover hSourceGeom hmpos hX hbI hbv hseam hCurveI hΩI hrI hφI
  have hQ : StrictMonoOn Q (Iio 0) := negativePowerLabel_strictMono hmpos
  have htz : t < 0 := uEps_neg he.1
  have htX : t < X := curve.hab
  have hz := hQ huIn.2 htz hIn
  obtain ⟨_,hFC,hFM⟩ := rr64b2Sides_coneChartOrder curve hX hmpos hz.le
  let l₀ := if v < t then uIn else t
  let h₀ := if v < t then t else X
  have hl₀ : l₀ < h₀ := by
    by_cases hv₀ : v < t
    · simpa only [l₀,h₀,ite_eq_left hv₀] using hIn
    · simpa only [l₀,h₀,ite_eq_right hv₀] using htX
  have hth₀ : t ≤ h₀ := by
    by_cases hv₀ : v < t
    · simp only [h₀,ite_eq_left hv₀,le_rfl]
    · simpa only [h₀,ite_eq_right hv₀] using htX.le
  have hh₀ : h₀ ≤ X := by
    by_cases hv₀ : v < t
    · simpa only [h₀,ite_eq_left hv₀] using htX.le
    · simp only [h₀,ite_eq_right hv₀,le_rfl]
  have hzl₀ : Q uIn ≤ Q l₀ := by
    by_cases hv₀ : v < t
    · simp only [l₀,ite_eq_left hv₀,le_rfl]
    · simpa only [l₀,ite_eq_right hv₀] using hz.le
  have hSide₀ : h₀ ≤ t ∨ t ≤ l₀ := by
    by_cases hv₀ : v < t
    · exact Or.inl (by simp only [h₀,ite_eq_left hv₀,le_rfl])
    · exact Or.inr (by simp only [l₀,ite_eq_right hv₀,le_rfl])
  let slab := P₀ ∩ Prod.snd ⁻¹' Icc l₀ h₀
  let D := Z '' slab
  obtain ⟨hD,hEval⟩ := rr64b2Sides_ambientChartSlab curve hX hmpos
    hIn hl₀ hth₀ hh₀ hz.le hzl₀ hSol hCover hSide₀
  have hTD : T ⊆ D := by
    apply image_mono
    intro p hp'
    have hps : p ∈ S := hp'.1
    have hs := hp'.2
    change p.2 ∈ (if v < t then Iio t else Ioi t) at hs
    refine ⟨hSourceGeom hps,?_⟩
    change p.2 ∈ Icc l₀ h₀
    by_cases hv₀ : v < t
    · simp only [l₀,h₀,ite_eq_left hv₀] at hs ⊢
      exact ⟨(hSourceGeom hps).1.trans (hSourceGeom hps).2.2.1,hs.le⟩
    · simp only [l₀,h₀,ite_eq_right hv₀] at hs ⊢
      exact ⟨hs.le,hps.2⟩
  obtain ⟨hbl,hlv,hv,hvTop,hlV,hFibre,_,_,_,hPSmooth,_⟩ :=
    rrF1T2_matchingCurveSideFibre (u := b) hn hΛ hc huIn he hbI curve hCurveI
  let vB := vCurveEps c Λ eps b
  let lB := if t < vB then t else b
  have hvB : vB = v := hbv
  change b ≤ lB at hbl
  change lB < vB at hlv
  change vB < 0 at hv
  change vB ≤ X at hvTop
  change Q lB < Q vB at hlV
  change ∀ y ∈ Icc lB vB, (b,y) ∈ I at hFibre
  change ContDiffOn ℝ 3 PG (Icc (Q lB) (Q vB)) at hPSmooth
  simp only [lB,hvB] at hbl hlv hv hvTop hlV hFibre hPSmooth
  have hFibreD (y : ℝ) (hy : y ∈ Icc l v) : (b,y) ∈ slab := by
    have hyI := hFibre y hy
    refine ⟨⟨hbI.1,hbI.2,hyI.2.2.1,hy.2.trans hvTop⟩,?_⟩
    change y ∈ Icc l₀ h₀
    by_cases hv₀ : v < t
    · rw [show l₀ = uIn from ite_eq_left hv₀,show h₀ = t from ite_eq_left hv₀]
      exact ⟨hbI.1.trans hyI.2.2.1,hy.2.trans hv₀.le⟩
    · have htv : t < v := lt_of_le_of_ne (le_of_not_gt hv₀) hseam.symm
      rw [show l₀ = t from ite_eq_right hv₀,show h₀ = X from ite_eq_right hv₀]
      exact ⟨by simpa only [l,ite_eq_left htv] using hy.1,hy.2.trans hvTop⟩
  have hQSide : V ≤ Q t ∨ Q t ≤ Q l := by
    by_cases hv₀ : v < t
    · exact Or.inl (hQ hv htz hv₀).le
    · have htv : t < v := lt_of_le_of_ne (le_of_not_gt hv₀) hseam.symm
      exact Or.inr (by rw [show l = t from ite_eq_left htv])
  have hVtop : V ≤ Q X := hQ.monotoneOn hv hX hvTop
  have hJb : Jb ⊆ J := Icc_subset_Icc
    (hQ.monotoneOn huIn.2 (hlv.trans hv) (hbI.1.trans hbl)) hVtop
  have hEb := rr64b2Sides_coneAnomalyOnFibre curve hX hmpos hVtop hQSide
  have hCurveSol : IsDoubleNullSolution 3 Λ I curve.OmegaEpsSq curve.radiusEps curve.phiEps := by
    change curve.domainEps = I at hCurveI
    rw [← hCurveI]
    exact curve.solutionEps
  have hLSmooth : ContDiffOn ℝ 3 LG Jb :=
    rr64b2Sides_lapseFibreSmooth hlv hv hmpos hCurveSol.2.1 hCurveSol.2.2.1
      hCurveSol.2.2.2.2.2.1 hFibre hEb
  obtain ⟨hbmap,hLEq,hREq,hPEq⟩ :=
    rr64b2Sides_matchingSlabAgreement hmpos hlv hv (F := F) (E := E) (D := D) (Ωhat := Ω)
      (rhat := r) (φhat := φ) hΩI hrI hφI (hFC.mono hJb) (hFM.mono hJb) (by
        intro y hy
        have hySlab := hFibreD y hy
        obtain ⟨hBack,hLap⟩ := hEval (b,y) hySlab
        exact ⟨hFibre y hy,mem_image_of_mem Z hySlab,hLap,congrArg rp hBack,congrArg φp hBack⟩)
  exact ⟨hbl,hlv,hlV,hVtop,hQSide,hLSmooth,hPSmooth,D,hD,hTD,hbmap,hLEq,hREq,hPEq⟩

end CriticalCollapse.FrontierSIDES
