module

public import CriticalCollapse.Section4.RegionIIExistence
public import CriticalCollapse.Proofs.RiiOwnerC.RegionIIExistenceProof
public import CriticalCollapse.Proofs.CovRootA.StandingPaperInterior
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.B0ChainA.JetsFromConvergence

@[expose] public section

namespace CriticalCollapse.FrontierCut

open Set B0 B0x287 Elem CovRootA

/-- The curve is strictly above the centre on the small background triangle
(COVERING L.89–93, BRANCH-ZERO L.42–48). -/
theorem curveAboveCentre {n : ℕ} {Λ uIn : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1) :
    ∀ u ∈ Ico uIn 0, u < b0vC n Λ u := by
  intro u hu
  have hK := b0K_pos n hΛ
  have hAbs : |u| ≤ |uIn| := by rw [abs_of_neg hu.2, abs_of_neg huIn]; linarith [hu.1]
  have hPow := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg u) hAbs (by positivity : 0 ≤ b0c n ^ 2 + 1)) hK.le).trans_lt hP1
  have he : |u| ^ (b0c n ^ 2 + 2) = |u| ^ (b0c n ^ 2 + 1) * |u| := by
    rw [show b0c n ^ 2 + 2 = (b0c n ^ 2 + 1) + 1 by ring,
      Real.rpow_add (abs_pos.mpr hu.2.ne), Real.rpow_one]
  have h := mul_lt_mul_of_pos_right hPow (abs_pos.mpr hu.2.ne)
  unfold b0vC
  rw [he, abs_of_neg hu.2] at ⊢
  rw [abs_of_neg hu.2] at h
  nlinarith only [h]

/-- Graph node COV-RESTRICT-BG(e) (COVERING L.104, arXiv v1 L.1605–1614,
L.1608–1609 and L.2351–2358). Identify the sealed Region II solution with the
fixed paper-gauge background by centre-triangle uniqueness and restrict
its preliminary estimates and the two relative gamma estimates. -/
theorem covRestrictPaperEstimates (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ {uIn V0 : ℝ} {Ω r φ : ℝ × ℝ → ℝ},
    uIn ∈ Ico (-U) 0 → 0 < V0 → (b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1) →
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
    ∀ u1 ∈ Ico uIn 0,
      let D := b0D u1
      let rp := fun p => r (toUV n p)
      let γ := fun p => paperLapse n Ω p / partialV D rp p
      let q := b0c n ^ 2
      let γB := fun p : ℝ × ℝ =>
        ((4 : ℝ) ^ (2 * q - 1 / 2) * |p.2| ^ q * |p.1| ^ (-q) +
          |Λ| / (4 * (q + 2)) * |p.1| ^ 2)⁻¹
      (∀ p ∈ B0.regionII n Λ u1,
        C⁻¹ * (|p.2| ^ q * |p.1| ^ (-q) + |p.1| ^ 2)⁻¹ ≤ γ p ∧
        γ p ≤ C * (|p.2| ^ q * |p.1| ^ (-q) + |p.1| ^ 2)⁻¹ ∧
        C⁻¹ * (1 + |p.1| ^ (q + 2) * |p.2| ^ (-q)) ≤ partialV D rp p ∧
        partialV D rp p ≤ C * (1 + |p.1| ^ (q + 2) * |p.2| ^ (-q)) ∧
        C⁻¹ * (|p.1| ^ q * |p.2| ^ (-q)) ≤ paperLapse n Ω p ∧
        paperLapse n Ω p ≤ C * (|p.1| ^ q * |p.2| ^ (-q)) ∧
        |rp p - -p.1 / 2| ≤ C * |p.1| ^ (q + 2) ∧
        |partialU D rp p + 1 / 2| ≤ C * |p.1| ^ 2 ∧
        |γ p - γB p| ≤ C * (|γB p| * |p.1| ^ (2 - b0alpha n)) ∧
        |γ p - gammaA (b0c n) Λ p| ≤ C * (|gammaA (b0c n) Λ p| * |p.1| ^ (2 - b0alpha n))) ∧
      (let P := toUV n '' B0.regionII n Λ u1 ∪ coneC0minus u1
       ∀ u ∈ Ico u1 0,
         |Ω (u,0) / partialV P r (u,0) - 4 * (q + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| ≤
           C * (|4 * (q + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| * |u| ^ (2 - b0alpha n))) := by
  obtain ⟨U, hU, C, hC, hSealed⟩ := RiiOwnerC.regionIIExistence_proof n hn (b0c n) (b0Par_c_pos n hn)
    (b0c_sq_eq n hn) Λ hΛ
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn V0 Ω r φ huIn hV0 hP1 hSOL u1 hu1
  obtain ⟨Ω0,r0,φ0,ΩV,rV,φV,hs0,hCenter,_,hBar, hChart,_,_,hPre,_,_,_,_,hTrace⟩ := hSealed uIn huIn
  have hDom : CriticalCollapse.regionI (b0c n) Λ uIn ∪ CriticalCollapse.regionII (b0c n) Λ uIn =
      b0D uIn := by
    rw [← B0in286.b0RegionI_eq_regionI hn, ← covRegionII_eq_source hn]
    exact regionI_union_regionII hΛ (curveAboveCentre hΛ huIn.2 hP1)
  rw [hDom] at hs0 hCenter hPre
  have hPaper := covPaperCentre_fromSolution_of_inputs hn huIn.2 hV0 hSOL
  have hMon := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ huIn.2 hV0 hSOL
  have hDiag0 (t : ℝ) (ht : t ∈ Ico uIn 0) :
      r0 (t,t) = 0 ∧ partialV (b0D uIn) r0 (t,t) = 1 / 2 ∧
        Ω0 (t,t) = 1 ∧ φ0 (t,t) = phiCenterLog (b0c n) t := by
    have hp : (t,t) ∈ b0D uIn := ⟨ht.1,le_rfl,ht.2⟩
    have h := hCenter.2 _ hp rfl
    exact ⟨(hCenter.1 _ hp).2.mpr rfl,h.1,h.2.2.2.2.1,h.2.1⟩
  have hS0 := hs0 2 le_rfl
  have hMon0 := B0.b0Mono hΛ (hS0.2.2.2.1.of_le (by norm_num)) hS0.2.2.2.2.2.1
    (fun p hp => (hS0.2.2.2.2.2.2 p hp).2.1)
    (fun t ht => (hDiag0 t ht).1) (fun t ht => (hDiag0 t ht).2.1)
  have hAgree (p : ℝ × ℝ) (hp : p ∈ b0D uIn) :
      Ω0 p = paperLapse n Ω p ∧ r0 p = r (toUV n p) ∧ φ0 p = φ (toUV n p) := by
    have htri : CentreExt.centreTriangle p.1 p.2 ⊆ b0D uIn :=
      fun x hx => ⟨hp.1.trans hx.1,hx.2.1,hx.2.2.trans_lt hp.2.2⟩
    apply Gcc258.gtContC_compareAt hΛ hS0 (hPaper.1 2 le_rfl) hp.2.1 htri htri
    · exact fun x hx hx' => (half_pos (sub_pos.mpr hx')).trans_le (hMon0 x hx).2.2
    · exact fun x hx hx' => (half_pos (sub_pos.mpr hx')).trans_le (hMon x hx).2.2
    · exact fun t ht => hDiag0 t ⟨hp.1.trans ht.1,ht.2.trans_lt hp.2.2⟩
    · exact fun t ht => hPaper.2 t ⟨hp.1.trans ht.1,ht.2.trans_lt hp.2.2⟩
  intro D rp γ q γB
  have hAlpha : alphaC (b0c n) = b0alpha n := by unfold alphaC b0alpha; ring
  constructor
  · intro p hp
    have hDom₁ := regionI_union_regionII hΛ (fun t ht =>
      curveAboveCentre hΛ huIn.2 hP1 t ⟨hu1.1.trans ht.1,ht.2⟩)
    have hpD : p ∈ b0D u1 := hDom₁ ▸ Or.inr hp
    have hSub : b0D u1 ⊆ b0D uIn := b0D_restrict hu1.1 ▸ inter_subset_left
    have hpR : p ∈ CriticalCollapse.regionII (b0c n) Λ uIn :=
      covRegionII_eq_source hn Λ uIn ▸ (show p ∈ B0.regionII n Λ uIn from ⟨hu1.1.trans hp.1,hp.2⟩)
    have hr0Eq : EqOn r0 (fun t => r (toUV n t)) (b0D uIn) := fun t ht => (hAgree t ht).2.1
    have hDrv := (hPaper.1 2 le_rfl).2.2.2.1.differentiableOn (by norm_num) p (hSub hpD)
    have hVeq := (Model2.partialV_subset hSub (uniqueDiffOn_b0D hu1.2) hpD hDrv).trans
      (Calc.partialV_congr hr0Eq (hSub hpD)).symm
    have hUeq := (Model2.partialU_subset hSub (uniqueDiffOn_b0D hu1.2) hpD hDrv).trans
      (Calc.partialU_congr hr0Eq (hSub hpD)).symm
    obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,_,_,_,_,_⟩ := hPre p hpR
    simpa only [γ,γB,q,D,rp,hVeq,hUeq, ← (hAgree p (hSub hpD)).1,
      ← (hAgree p (hSub hpD)).2.1,hAlpha] using ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩
  · intro P u hu
    let A := toUV n '' B0.regionII n Λ uIn
    let P0 := A ∪ coneC0minus uIn
    have hA : regionIIV n (b0c n) Λ uIn = A := by
      unfold regionIIV
      rw [← covRegionII_eq_source hn Λ uIn]
      rfl
    have hB0 : IsDoubleNullSolution 3 Λ P0 ΩV rV φV := by
      rw [hA] at hBar
      exact hBar
    have hBefore : b0D uIn = B0.regionI n Λ uIn ∪ B0.regionII n Λ uIn :=
      (regionI_union_regionII hΛ (curveAboveCentre hΛ huIn.2 hP1)).symm
    have hToP : P0 ⊆ b0P n uIn V0 := by
      rintro p (⟨x, hx, rfl⟩ | hp)
      · have hD : x ∈ b0D uIn := hBefore.symm ▸ Or.inr hx
        exact ⟨hx.1,hx.2.1,
          (b0Vchart_le_iff (by omega) hx.2.1 hx.2.2.2).2 hD.2.1,
          (b0Vchart_neg hx.2.2.2).le.trans hV0.le⟩
      · exact ⟨hp.1,hp.2.1,by rw [hp.2.2]; exact (b0Vchart_neg hp.2.1).le,
          by rw [hp.2.2]; exact hV0.le⟩
    have hOcc (u : ℝ) (hu : u ∈ Ico u1 0) : (u,0) ∈ P := Or.inr ⟨hu.1,hu.2,rfl⟩
    have hSub : P ⊆ P0 := union_subset_union
      (image_mono (show B0.regionII n Λ u1 ⊆ B0.regionII n Λ uIn from fun _ h => ⟨hu1.1.trans h.1,h.2⟩))
      (show coneC0minus u1 ⊆ coneC0minus uIn from fun _ h => ⟨hu1.1.trans h.1,h.2⟩)
    have eA (p : ℝ × ℝ) (hp : p ∈ A) : ΩV p = Ω p ∧ rV p = r p := by
      rcases hp with ⟨x,hx,rfl⟩
      have hxD : x ∈ b0D uIn := hBefore.symm ▸ Or.inr hx
      have hxR := (covRegionII_eq_source hn Λ uIn) ▸ hx
      obtain ⟨er,_,eΩ⟩ := hChart x hxR
      obtain ⟨hΩx,hrx,_⟩ := hAgree x hxD
      refine ⟨?_,by exact er.trans hrx⟩
      rw [hΩx] at eΩ
      have hJ : 2 * (n : ℝ) * |b0Vchart n x.2| ^ (2 * (n : ℝ) - 1) ≠ 0 := by
        have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        exact (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg hx.2.2.2).ne) _)).ne'
      change ΩV (toUV n x) = _ at eΩ
      rw [eΩ, paperLapse]
      exact mul_div_cancel₀ _ hJ
    have eΩ := B0ChainA.reg41_extension_unique (by omega : 1 ≤ n) hΛ
      hB0.2.2.1.continuousOn (hSOL.1.2.2.1.continuousOn.mono hToP)
      (fun p hp => (eA p hp).1)
    have er := B0ChainA.reg41_extension_unique (by omega : 1 ≤ n) hΛ
      hB0.2.2.2.1.continuousOn (hSOL.1.2.2.2.1.continuousOn.mono hToP)
      (fun p hp => (eA p hp).2)
    have hPoint := hOcc u hu
    have hV := Model2.partialV_subset hSub (uniqueDiffOn_regionIIClosure hn hΛ) hPoint
      (hB0.2.2.2.1.differentiableOn (by norm_num) _ (hSub hPoint))
    have hV' := (Calc.partialV_congr (er.mono hSub) hPoint).symm.trans hV
    have h := hTrace u ⟨hu1.1.trans hu.1,hu.2⟩
    rw [hA] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hGamma⟩ := h
    rw [hV', ← eΩ (hSub hPoint)]
    have hCone : coneC0Minus uIn = coneC0minus uIn := rfl
    simpa only [hAlpha,P0,q,hCone] using hGamma

end CriticalCollapse.FrontierCut
