module

public import CriticalCollapse.Proofs.BnChainB.SecondStripPullback
public import CriticalCollapse.Proofs.BnChainB.PrescribedMixedOverlap
public import CriticalCollapse.Proofs.BnChainA.PrescribedOldChart

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 BnChainA DoubleNull Elem GammaCe Geom LocRi191 Rrx294 RrChainC

/-- BNCD-Z (BNCD-CLOSE §3.3), application of all H5 rows to one
retained development. The two developments have the same prescribed
outgoing radius and scalar and the same normalized centre. The
second-strip estimates retain their original constant and apply at
the closed physical seams. -/
theorem bncdZ_prescribed_H5_on_retained
    {n : ℕ} (hn : 1 ≤ n) {Λ uIn ε v VC V₀ vStar Vcut b : ℝ}
    (hΛ : Λ < 0) (hu : uIn < uEps ε) (hb : uEps ε < b) (hb0 : b < 0)
    (hStar : vStar < 0) (htStar : uEps ε ≤ vStar)
    (hVC : VC < 0) (hLV : b0VGamma n (uEps ε) ≤ VC)
    (hV₀ : 0 < V₀) (hCut : Vcut ∈ Icc 0 V₀)
    {Ω₀ r₀ φ₀ Ω r φ Ωd rd φd : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    {D : NonCollapsingInteriorData (uEps ε) ε Λ}
    (E : NonCollapsingExteriorData D v VC V₀)
    (hDom : E.domain = b0P n uIn V₀) (hΩ : E.OmegaSq = Ω₀) (hr : E.radius = r₀)
    {K Ki : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K Ki (Icc (b0VGamma n (uEps ε)) V₀) (Icc (uEps ε) (K V₀)))
    (hKc : EqOn K (inverseOutgoingChart n)
      (Icc (b0VGamma n (uEps ε)) (b0VGamma n b)))
    (d : BackwardDevelopment 3 Λ (kM uIn (uEps ε) (K V₀)) (dataM uIn (uEps ε) (K V₀))
      centerLine a Ωd rd φd) :
    let t := uEps ε
    let L := b0VGamma n t
    let H := bnc01CommonCoordinate n vStar
    let P := kM uIn t (H Vcut)
    let W := Icc (H VC) (H 0)
    let Q := Icc uIn t ×ˢ W
    let c₂ := b0c n ^ (2 : ℕ)
    let F := fun V => ∫ z in (0 : ℝ)..V,
      (2*|t|^c₂/(Ω₀ (t,z)/partialV (b0P n uIn V₀) r₀ (t,z)))^(ε*(2-ε))
    let fi := Function.invFunOn F (Icc VC 0)
    let x := F ∘ Function.invFunOn H (Icc L V₀)
    let Ωw := fun p : ℝ × ℝ => d.lapse (p.1,K (fi p.2)) *
      derivWithin K (Icc VC 0) (fi p.2) * Real.exp (-coneLogJacobian E c₂ (fi p.2))
    let rw := fun p : ℝ × ℝ => d.radius (p.1,K (fi p.2))
    let φw := fun p : ℝ × ℝ => d.scalar (p.1,K (fi p.2))
    let Ωξ := paperChartLapse W x Ωw
    let rξ := paperChartField x rw
    let φξ := paperChartField x φw
    IsDoubleNullSolution 3 Λ P Ω r φ →
    (∀ p ∈ P, p ∉ centerLine → 0 < r p) →
    (∀ p ∈ P ∩ centerLine, r p = 0 ∧ partialV P r p = 1/2 ∧ Ω p = 1 ∧ φ p = a p.1) →
    (∀ y ∈ Icc t (H Vcut), 0 < partialV P r (t,y)) →
    (∀ V ∈ Icc L Vcut, r (t,H V) = r₀ (t,V) ∧ φ (t,H V) = (1-ε)*φ₀ (t,V)) →
    (∀ V ∈ Icc L V₀, d.radius (t,K V) = r₀ (t,V) ∧ d.scalar (t,K V) = (1-ε)*φ₀ (t,V)) →
    strip2 uIn t VC ⊆ (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain →
    ∀ M : ℝ, 1 ≤ M →
    (∀ p ∈ Q, M⁻¹ ≤ Ωξ p ∧ Ωξ p ≤ M ∧ 0 ≤ rξ p ∧ rξ p ≤ M ∧
      |partialV Q rξ p|+|partialV Q φξ p|+|partialV Q (fun q => Real.log (Ωξ q)) p| ≤ M) →
    1 ≤ M ∧ ∀ p ∈ Q, M⁻¹ ≤ Ω p ∧ Ω p ≤ M ∧ 0 ≤ r p ∧ r p ≤ M ∧
      |partialV P r p|+|partialV P φ p|+|partialV P (fun q => Real.log (Ω q)) p| ≤ M := by
  intro t L H P W Q c₂ F fi x Ωw rw φw Ωξ rξ φξ
    hSol hPos hCentre hSlope hTrace hOut hCovered M hM hRows
  let A := b0VGamma n uIn
  have ht0 : t < 0 := hb.trans hb0
  have hA : A < L := (b0Vchart_lt_iff hn (hu.trans ht0) ht0).2 hu
  have hHL : H L = t := bnc01_common_centre hn hStar htStar
  have hHA : H A = uIn := bnc01_common_centre hn hStar (hu.le.trans htStar)
  have hm : StrictMono H := (bnc01_common_smooth hn hStar).2.1
  have hJ₁ : IsIncrDiffeoOn 4 H (Function.invFunOn H (Icc A V₀))
      (Icc A V₀) (Icc uIn (H V₀)) := by
    have hd := (bnc01_common_compact_charts hn hStar (hA.trans (hLV.trans_lt (hVC.trans hV₀)))).1
    change IsIncrDiffeoOn 4 H (Function.invFunOn H (Icc A V₀))
      (Icc A V₀) (Icc (H A) (H V₀)) at hd
    rwa [hHA] at hd
  obtain ⟨Γ,hΓ,hΓc,hΓchart,_,_⟩ := bndO1_extended_prescribed_chart hn hu hb hb0 hV₀ hK hKc
  let Hi := Function.invFunOn H (Icc A V₀)
  let χ := Γ ∘ Hi
  have hχ := bnc01_diffeomorphism_comp hJ₁.symm hΓchart
  have hHiC (y : ℝ) (hy : y ∈ Icc uIn t) : Hi y = b0VGamma n y := by
    have hyV : b0VGamma n y ∈ Icc A V₀ :=
      ⟨(b0Vchart_le_iff hn (hu.trans ht0) (hy.2.trans_lt ht0)).2 hy.1,
        (b0Vchart_neg (hy.2.trans_lt ht0)).le.trans hV₀.le⟩
    have hyH : H (b0VGamma n y) = y := bnc01_common_centre hn hStar (hy.2.trans htStar)
    exact (congrArg Hi hyH.symm).trans (hJ₁.leftInvOn hyV)
  have hχId : EqOn χ id (Icc uIn t) := by
    intro y hy
    change Γ (Hi y) = y
    rw [hHiC y hy]
    exact hΓc y hy
  have hHB : t < H Vcut := by
    rw [← hHL]
    exact hm ((hLV.trans_lt hVC).trans_le hCut.1)
  have hXB : H Vcut ≤ H V₀ := hm.monotone hCut.2
  have hχB : χ (H Vcut) = K Vcut := by
    change Γ (Hi (H Vcut)) = _
    have he : Hi (H Vcut) = Vcut :=
      hJ₁.leftInvOn ⟨hA.le.trans (hLV.trans (hVC.le.trans hCut.1)),hCut.2⟩
    rw [he]
    exact hΓ ⟨hLV.trans (hVC.le.trans hCut.1),hCut.2⟩
  have hχR := (bnasm_native_chart_restrict hχ
    ⟨le_rfl,hu.le.trans (hHB.le.trans hXB)⟩ ⟨hu.le.trans hHB.le,hXB⟩ (hu.trans hHB)).1
  have hχBX : χ (H Vcut) ≤ K V₀ := by
    rw [hχB]
    exact hK.strictMonoOn.monotoneOn ⟨hLV.trans (hVC.le.trans hCut.1),hCut.2⟩
      ⟨hLV.trans (hVC.le.trans hV₀.le),le_rfl⟩ hCut.2
  have hTrace' (y : ℝ) (hy : y ∈ Icc t (H Vcut)) :
      r (t,y) = d.radius (t,χ y) ∧ φ (t,y) = d.scalar (t,χ y) := by
    have hyJ : y ∈ Icc uIn (H V₀) := ⟨hu.le.trans hy.1,hy.2.trans hXB⟩
    have hyH : H (Hi y) = y := hJ₁.rightInvOn hyJ
    have hV : Hi y ∈ Icc L Vcut := by
      refine ⟨hm.le_iff_le.mp ?_,hm.le_iff_le.mp ?_⟩
      · rw [hyH,hHL]; exact hy.1
      · rw [hyH]; exact hy.2
    have hV' : Hi y ∈ Icc L V₀ := Icc_subset_Icc_right hCut.2 hV
    change r (t,y) = d.radius (t,Γ (Hi y)) ∧ φ (t,y) = d.scalar (t,Γ (Hi y))
    rw [hΓ hV']
    obtain ⟨hr₁,hφ₁⟩ := hTrace _ hV
    rw [hyH] at hr₁ hφ₁
    exact ⟨hr₁.trans (hOut _ hV').1.symm,hφ₁.trans (hOut _ hV').2.symm⟩
  have hAgree := bncdZ_retained_eq_prescribed_on_overlap hΛ hu hHB hχR hχId hχBX d
    hSol hPos hCentre hSlope hTrace'
  have hSeam : t ≤ H VC := by rw [← hHL]; exact hm.monotone hLV
  have hWS : W ⊆ Icc uIn (H Vcut) :=
    Icc_subset_Icc (hu.le.trans hSeam) (hm.monotone hCut.1)
  have hQ : Q ⊆ P := by
    intro p hp
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans (hSeam.trans hp.2.1),
      hp.2.2.trans (hm.monotone hCut.1)⟩
  have hFields (p : ℝ × ℝ) (hp : p ∈ Q) :
      Ω p = Ωξ p ∧ r p = rξ p ∧ φ p = φξ p := by
    rcases p with ⟨u,y⟩
    have hy := hp.2
    have hy' : y ∈ Icc uIn (H V₀) :=
      Icc_subset_Icc_right hXB (hWS hy)
    have hyH : H (Hi y) = y := hJ₁.rightInvOn hy'
    have hV : Hi y ∈ Icc VC 0 :=
      ⟨hm.le_iff_le.mp (by rw [hyH]; exact hy.1),
        hm.le_iff_le.mp (by rw [hyH]; exact hy.2)⟩
    have hV' : Hi y ∈ Icc L V₀ :=
      Icc_subset_Icc hLV hV₀.le hV
    have hMem : (u,χ y) ∈ d.domain := by
      change (u,Γ (Hi y)) ∈ d.domain
      rw [hΓ hV']
      exact hCovered (show (u,Hi y) ∈ strip2 uIn t VC from ⟨hp.1.1,hp.1.2,hV⟩)
    obtain ⟨hL,hR,hP⟩ := hAgree _ (hQ hp) hMem
    -- The inverse of the strictly increasing common chart has the same
    -- restriction to this strip for either original cone interval.
    have hX : EqOn x (F ∘ Hi) W := by
      intro z hz
      have hzJ := Icc_subset_Icc_right hXB (hWS hz)
      have hzH : H (Hi z) = z := hJ₁.rightInvOn hzJ
      have hzV : Hi z ∈ Icc L V₀ := by
        refine ⟨hm.le_iff_le.mp ?_,(hJ₁.mapsTo_inv hzJ).2⟩
        rw [hzH,hHL]
        exact hSeam.trans hz.1
      change F (Function.invFunOn H (Icc L V₀) z) = F (Hi z)
      have he : Function.invFunOn H (Icc L V₀) (H (Hi z)) = Hi z :=
        hm.injective.injOn.leftInvOn_invFunOn hzV
      rw [hzH] at he
      exact congrArg F he
    -- Compare the mixed-chart factors on the strip, where Γ and K agree.
    have hEqK : EqOn Γ K (Icc VC 0) := hΓ.mono (Icc_subset_Icc hLV hV₀.le)
    have hΓA : Γ A = uIn := hΓc uIn ⟨le_rfl,hu.le⟩
    have hΓTop : Γ V₀ = K V₀ := hΓ ⟨hLV.trans (hVC.le.trans hV₀.le),le_rfl⟩
    have hΓchart' : IsIncrDiffeoOn 4 Γ (Function.invFunOn Γ (Icc A V₀))
        (Icc A V₀) (Icc (Γ A) (Γ V₀)) := by
      rw [hΓA,hΓTop]
      exact hΓchart
    have hResult := bncdH5_common_fields_eq_direct_pullback hn E hDom hΩ hr hStar
      (hA.le.trans hLV) hVC hV₀.le hΓchart'
      (Ω := d.lapse) (r := d.radius) (φ := d.scalar) (Γ := Γ)
      (fun _ _ => rfl) hWS y hy (hχR.contDiffOn.differentiableOn (by norm_num) y (hWS hy)) u
    have hJac : derivWithin Γ (Icc VC 0) (Hi y) = derivWithin K (Icc VC 0) (Hi y) :=
      derivWithin_congr hEqK (hEqK hV)
    have hFi := (bncdH5_prescribed_second_strip_coordinate E hDom hΩ hr hVC hV₀.le).1
    have hCD := RrChainD.strip2G_actualChartC4 (a := c₂) E hVC hV₀.le
    rw [hFi] at hCD
    have hInv : fi ((F ∘ Hi) y) = Hi y := hCD.leftInvOn hV
    obtain ⟨hΩeq,hreq,hφeq⟩ := hResult
    change d.lapse (u,Γ (fi ((F ∘ Hi) y))) * derivWithin Γ (Icc VC 0) (fi ((F ∘ Hi) y)) *
      Real.exp (-coneLogJacobian E c₂ (fi ((F ∘ Hi) y))) * derivWithin (F ∘ Hi) W y =
        paperChartLapse (Icc uIn (H Vcut)) χ d.lapse (u,y) at hΩeq
    change d.radius (u,Γ (fi ((F ∘ Hi) y))) = paperChartField χ d.radius (u,y) at hreq
    change d.scalar (u,Γ (fi ((F ∘ Hi) y))) = paperChartField χ d.scalar (u,y) at hφeq
    rw [hInv,hEqK hV,hJac] at hΩeq
    rw [hInv,hEqK hV] at hreq hφeq
    change Ω (u,y) = Ωξ (u,y) ∧ r (u,y) = rξ (u,y) ∧ φ (u,y) = φξ (u,y)
    refine ⟨hL.trans ?_,hR.trans ?_,hP.trans ?_⟩
    · change _ = d.lapse (u,K (fi (x y))) * derivWithin K (Icc VC 0) (fi (x y)) *
        Real.exp (-coneLogJacobian E c₂ (fi (x y))) * derivWithin x W y
      rw [hX hy,derivWithin_congr hX (hX hy),hInv]
      exact hΩeq.symm
    · change _ = d.radius (u,K (fi (x y)))
      rw [hX hy,hInv]
      exact hreq.symm
    · change _ = d.scalar (u,K (fi (x y)))
      rw [hX hy,hInv]
      exact hφeq.symm
  have hUD : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc (hm hVC))
  have transfer {f g : ℝ × ℝ → ℝ} (hEq : EqOn f g Q) (hCont : ContDiffOn ℝ 1 f P)
      {p : ℝ × ℝ} (hp : p ∈ Q) : partialV P f p = partialV Q g p :=
    (Model2.partialV_subset hQ hUD hp (hCont.differentiableOn one_ne_zero p (hQ hp))).symm.trans
      (DoubleNull.partialV_congr hEq hp)
  have hLog := hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  refine ⟨hM,?_⟩
  intro p hp
  rw [(hFields p hp).1,(hFields p hp).2.1,
    transfer (fun q hq => (hFields q hq).2.1) (hSol.2.2.2.1.of_le (by norm_num)) hp,
    transfer (fun q hq => (hFields q hq).2.2) (hSol.2.2.2.2.1.of_le (by norm_num)) hp,
    transfer (fun q hq => congrArg Real.log (hFields q hq).1) (hLog.of_le (by norm_num)) hp]
  exact hRows p hp

end CriticalCollapse.BnChainB
