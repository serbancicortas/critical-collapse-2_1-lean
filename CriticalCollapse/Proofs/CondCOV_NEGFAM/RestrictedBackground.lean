module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.CutGeometry
public import CriticalCollapse.Proofs.B0ChainA.InteriorSelected
public import CriticalCollapse.Proofs.FrontierBP.Background
import CriticalCollapse.Proofs.FrontierCut.RestrictExterior
import CriticalCollapse.Proofs.B0Univ.Background
import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
import CriticalCollapse.Proofs.CovRootA.JetRestriction
import CriticalCollapse.Proofs.CovRootA.RegionIInterior
import CriticalCollapse.Proofs.CextO.Locality
import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry

@[expose] public section

namespace CriticalCollapse.Cond.NegativeCut

open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem FrontierBP
open scoped ContDiff

set_option autoImplicit false

/- Incoming-cone restriction for COV-ROOT, using the established geometric estimates. -/

private theorem b0vOfV_eq_neg_pow (n : ℕ) (V : ℝ) :
    b0vOfV n V = -|V| ^ (2 * n) := by
  unfold b0vOfV
  rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem restrictPartialU {S T : Set (ℝ × ℝ)} (hST : S ⊆ T)
    (hS : UniqueDiffOn ℝ S) {f g : ℝ × ℝ → ℝ}
    (hfg : EqOn f g S) (hg : DifferentiableOn ℝ g T) :
    EqOn (partialU S f) (partialU T g) S :=
  fun p hp => (DoubleNull.partialU_congr hfg hp).trans
    (Model2.partialU_subset hST hS hp (hg p (hST hp)))

/-- Restrict the standing background to a later incoming label. An intermediate
label where the matching curve is above the centre gives the ambient
regularity for restricting the Region II estimates. -/
theorem restrict_incoming
    {n : ℕ} (hn : 4 ≤ n) {Λ κ CE CI a b s V₀ : ℝ} (hΛ : Λ < 0)
    (hab : a ≤ b) (hbs : b < s) (hs : s < 0) (hV₀ : 0 < V₀)
    (hShape : ∀ u ∈ Ico b 0, u < b0vC n Λ u)
    (hP1 : b0K n Λ * |s| ^ (b0c n ^ 2 + 1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI a V₀ Ω r φ) :
    IsB0Background n Λ κ CE CI s V₀ Ω r φ := by
  have has : s ∈ Ico a 0 := ⟨hab.trans hbs.le, hs⟩
  have hSol := CovRootA.covRestrictDerived_sol_of_inputs hn has hV₀ hBg.1
  have hExt := B0Univ.b0Extpos_restrict hV₀ hBg.1 hBg.2.2.1 has
  obtain ⟨hSolA, hInterior, _, hPos, _, hCI, hCE, hII, hExterior⟩ := hBg
  have hP : b0P n s V₀ ⊆ b0P n a V₀ := fun _ hp => ⟨has.1.trans hp.1, hp.2⟩
  have hD : b0D s ⊆ b0D a := fun _ hp => ⟨has.1.trans hp.1, hp.2⟩
  have hEP : regionExt a V₀ ⊆ b0P n a V₀ := fun _ hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hES : regionExt s V₀ ⊆ regionExt a V₀ := fun _ hp => ⟨has.1.trans hp.1, hp.2⟩
  have hSolE := Model2.isDoubleNullSolution_mono hSolA.1 hEP
    (CovRootA.uniqueDiffOn_regionExt hV₀)
  have hRadiusE (p : ℝ × ℝ) (hp : p ∈ regionExt a V₀) : r p ≠ 0 := by
    obtain ⟨h0, h1, h2⟩ := hPos.2 p hp
    exact (h2.trans_le (h1.trans h0)).ne'
  have hExteriorS := (FrontierCut.covRestrictExterior (n := n) (κ := κ) (C_E := CE)
    has hV₀ hRadiusE ⟨hSolE, (fun _ _ => rfl : EqOn Ω Ω _),
      (fun _ _ => rfl : EqOn r r _), (fun _ _ => rfl : EqOn φ φ _), hExterior⟩).2.2.2.2
  refine ⟨hSol, ?_, hExt, ⟨?_, fun p hp => hPos.2 p (hES hp)⟩,
    fun W hW => b0Data_fromSolution_of_inputs hn hΛ hs hW hSol hExt, hCI, hCE, ?_, hExteriorS⟩
  · intro p hp
    rw [Model2.partialV_subset hD (uniqueDiffOn_b0D hs) hp
      ((hSolA.2.1 1).2.1.differentiableOn (by norm_num) p (hD hp))]
    exact hInterior p (hD hp)
  · intro p hp
    exact hPos.1 p ⟨hP hp.1, fun hc => hp.2 ⟨hp.1.1, hc.2⟩⟩
  let A := toUV n '' B0.regionII n Λ a
  let B := toUV n '' B0.regionII n Λ b
  let S := toUV n '' B0.regionII n Λ s
  have hAB : B ⊆ A := image_mono (fun _ hp => ⟨hab.trans hp.1, hp.2⟩)
  have hSB : S ⊆ B := image_mono (fun _ hp => ⟨hbs.le.trans hp.1, hp.2⟩)
  have hHalf (p : ℝ × ℝ) (hp : p ∈ S) : B =ᶠ[𝓝 p] A := by
    have hp₁ : s ≤ p.1 := by
      obtain ⟨q, hq, rfl⟩ := hp
      exact hq.1
    filter_upwards [(continuous_fst.continuousAt.tendsto.eventually
      (eventually_gt_nhds (hbs.trans_le hp₁)) : ∀ᶠ q : ℝ × ℝ in 𝓝 p, b < q.1)] with q hq
    apply propext
    refine ⟨fun h => hAB h, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact ⟨w, ⟨hq.le, hw.2⟩, rfl⟩
  have hBP : B ⊆ b0P n a V₀ := by
    rintro _ ⟨p, hp, rfl⟩
    have hle : p.1 ≤ p.2 := (hShape p.1 ⟨hp.1, hp.2.1⟩).le.trans hp.2.2.1
    exact ⟨hab.trans hp.1, hp.2.1,
      (b0Vchart_le_iff (by omega : 1 ≤ n) hp.2.1 hp.2.2.2).2 hle,
      (b0Vchart_neg hp.2.2.2).le.trans hV₀.le⟩
  have hBU := (s1Region_domain hn (uIn := b) hΛ).unique
  have hSU := (s1Region_domain hn (uIn := s) hΛ).unique
  have hSolB := Model2.isDoubleNullSolution_mono hSolA.1 hBP hBU
  have hr := hSolB.2.2.2.1
  have hφ := hSolB.2.2.2.2.1
  let l := fun p => Real.log (Ω p)
  have hl : ContDiffOn ℝ 3 l B :=
    hSolB.2.2.1.log (fun p hp => (hSolB.2.2.2.2.2.1 p hp).ne')
  have hUS {f g : ℝ × ℝ → ℝ} := restrictPartialU hSB hSU (f := f) (g := g)
  have hU {f g h : ℝ × ℝ → ℝ}
      (e : EqOn f g S) (hg : DifferentiableOn ℝ g B)
      (e' : ∀ p ∈ S, g =ᶠ[𝓝[B] p] h) :
      ∀ p ∈ S, partialU S f p = partialU A h p :=
    fun p hp => (hUS e hg hp).trans
      ((CextO.partialU_germ_eventuallyEq (hHalf p hp) (e' p hp)).self_of_nhdsWithin (hSB hp))
  have hUB {f g : ℝ × ℝ → ℝ} (e : ∀ p ∈ S, f =ᶠ[𝓝[B] p] g) (p : ℝ × ℝ) (hp : p ∈ S) :=
    CextO.partialU_germ_eventuallyEq (hHalf p hp) (e p hp)
  have hVB {f g : ℝ × ℝ → ℝ} (e : ∀ p ∈ S, f =ᶠ[𝓝[B] p] g) (p : ℝ × ℝ) (hp : p ∈ S) :=
    CextO.partialV_germ_eventuallyEq (hHalf p hp) (e p hp)
  have hId (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (_ : p ∈ S) : f =ᶠ[𝓝[B] p] f := .rfl
  have hV {f : ℝ × ℝ → ℝ} (j : ℕ) (hf : ContDiffOn ℝ j f B) :
      EqOn ((partialV S)^[j] f) ((partialV A)^[j] f) S := by
    have hGerm (p : ℝ × ℝ) (hp : p ∈ S) (k : ℕ) :
        ((partialV B)^[k] f) =ᶠ[𝓝[B] p] ((partialV A)^[k] f) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using
          CextO.partialV_germ_eventuallyEq (hHalf p hp) ih
    exact fun p hp => (CovRootA.iteratePartialV_subset hSB hBU hSU j hf hp).trans
      ((hGerm p hp j).self_of_nhdsWithin (hSB hp))
  have hUR := hU (fun _ _ => rfl : EqOn r r S) (hr.differentiableOn (by norm_num)) (hId r)
  have hUφ := hU (fun _ _ => rfl : EqOn φ φ S) (hφ.differentiableOn (by norm_num)) (hId φ)
  have hUL := hU (fun _ _ => rfl : EqOn l l S) (hl.differentiableOn (by norm_num)) (hId l)
  have dr : ContDiffOn ℝ 3 (partialV B r) B := contDiffOn_partialV hr hBU
  have dφ : ContDiffOn ℝ 2 (partialV B φ) B := contDiffOn_partialV hφ hBU
  have dl : ContDiffOn ℝ 2 (partialV B l) B := contDiffOn_partialV hl hBU
  have ur : ContDiffOn ℝ 3 (partialU B r) B := contDiffOn_partialU hr hBU
  have ddφ : ContDiffOn ℝ 1 (partialV B (partialV B φ)) B := contDiffOn_partialV dφ hBU
  have ddr : ContDiffOn ℝ 2 (partialV B (partialV B r)) B := contDiffOn_partialV dr hBU
  have udr : ContDiffOn ℝ 2 (partialU B (partialV B r)) B := contDiffOn_partialU dr hBU
  have hR₀ := (CovRootA.iteratePartialV_subset hSB hBU hSU 1 (hr.of_le (by norm_num)))
  have hΦ₀ := (CovRootA.iteratePartialV_subset hSB hBU hSU 1 (hφ.of_le (by norm_num)))
  have hL₀ := (CovRootA.iteratePartialV_subset hSB hBU hSU 1 (hl.of_le (by norm_num)))
  have hR₂ := (CovRootA.iteratePartialV_subset hSB hBU hSU 2 (hr.of_le (by norm_num)))
  have hΦ₂ := (CovRootA.iteratePartialV_subset hSB hBU hSU 2 (hφ.of_le (by norm_num)))
  have hUU := hU (hUS (fun _ _ => rfl : EqOn r r S) (hr.differentiableOn (by norm_num)))
    (ur.differentiableOn (by norm_num)) (hUB (hId r))
  have hUVφ := hU hΦ₀ (dφ.differentiableOn (by norm_num)) (hVB (hId φ))
  have hUVL := hU hL₀ (dl.differentiableOn (by norm_num)) (hVB (hId l))
  have hUVVφ := hU hΦ₂ (ddφ.differentiableOn (by norm_num)) (hVB (hVB (hId φ)))
  have hUVVR := hU hR₂ (ddr.differentiableOn (by norm_num)) (hVB (hVB (hId r)))
  have hUUV := hU (hUS hR₀ (dr.differentiableOn (by norm_num)))
    (udr.differentiableOn (by norm_num)) (hUB (hVB (hId r)))
  have hn₁ : 1 ≤ n := by omega
  have hcm := (B0ChainA.hyp51_frozen_chart hn Λ s)
  have hCurve (p : ℝ × ℝ) (hp : p ∈ S) :
      (uCurve (b0c n) Λ (b0vOfV n p.2), p.2) ∈ S := by
    have hp' : (p.1, p.2) ∈ regionIIV n (b0c n) Λ s := hcm.1 ▸ hp
    obtain ⟨hb, hSeg⟩ := RiiOwnerB.regionIIV_horizontal hn (b0c_sq_eq n hn) hΛ hp'
    change _ ∈ toUV n '' B0.regionII n Λ s
    rw [b0vOfV_eq_neg_pow, hcm.1]
    exact hSeg _ ⟨hb, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hpS : p ∈ S := hp
    have old := hII.1 p (hAB (hSB hpS))
    have hPure {f : ℝ × ℝ → ℝ} (h₁ : ContDiffOn ℝ 1 f B)
        (h₂ : ContDiffOn ℝ 2 f B) (h₃ : ContDiffOn ℝ 3 f B) :
        partialV S f p = partialV A f p ∧
        partialV S (partialV S f) p = partialV A (partialV A f) p ∧
        partialV S (partialV S (partialV S f)) p =
          partialV A (partialV A (partialV A f)) p := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
        And.intro (hV 1 h₁ hpS) (And.intro (hV 2 h₂ hpS) (hV 3 h₃ hpS))
    obtain ⟨hvR, hvvR, hvvvR⟩ := hPure (hr.of_le (by norm_num)) (hr.of_le (by norm_num))
      (hr.of_le (by norm_num))
    obtain ⟨hvφ, hvvφ, hvvvφ⟩ := hPure (hφ.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ
    obtain ⟨hvL, hvvL, hvvvL⟩ := hPure (hl.of_le (by norm_num)) (hl.of_le (by norm_num)) hl
    have hvvvvR := hV 4 hr hpS
    have hvc := hV 1 (hl.of_le (by norm_num)) (hCurve p hp)
    have eqUVφ := hUVφ p hpS
    have eqUVL := hUVL p hpS
    have eqUVVφ := hUVVφ p hpS
    have eqUVVR := hUVVR p hpS
    have eqUUV := hUUV p hpS
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hvvvvR hvc
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at eqUVφ eqUVL eqUVVφ eqUVVR eqUUV
    dsimp only
    rw [hvR, hvφ, hvL, hvvR, hvvφ, hvvL, hvvvR, hvvvφ, hvvvL, hvvvvR, hvc,
      hUφ p hpS, hUL p hpS, hUU p hpS, eqUVφ, eqUVL, eqUVVφ, eqUVVR, eqUUV]
    exact old
  · intro p hp
    have hpS : p ∈ S := hp
    have hv := hV 1 (hr.of_le (by norm_num)) hpS
    simp only [Function.iterate_one] at hv
    rw [hUR p hpS, hv]
    exact hII.2.1 p (hAB (hSB hpS))
  · let I := B0.regionI n Λ a
    let J := B0.regionI n Λ s
    let rP := fun p => r (toUV n p)
    let φP := fun p => φ (toUV n p)
    let θ (D : Set (ℝ × ℝ)) (v : ℝ) :=
      let p := (uCurve (b0c n) Λ v, v)
      Real.sqrt (rP p) * partialV D φP p / partialV D rP p
    let φC := fun u => φ (u, b0VC n Λ u)
    let approx (D : Set (ℝ × ℝ)) := phiA (b0c n) Λ (θ D) φC
    have hIJ : J ⊆ I := fun _ hp => ⟨has.1.trans hp.1, hp.2⟩
    have hID : I ⊆ b0D a := fun p hp =>
      ⟨hp.1, hp.2.2.1, hp.2.2.2.trans_lt (b0vC_neg n hΛ hp.2.1)⟩
    have hJ : UniqueDiffOn ℝ J := by
      dsimp only [J]
      rw [B0in286.b0RegionI_eq_regionI hn,
        Ria279.regionI_eq_regionK (sq_pos_of_pos (b0Par_c_pos n hn))]
      exact Riabc272.riaBc_region_uniqueDiff (sq_nonneg _) (b0K_pos n hΛ) hs hP1
    have hApprox : EqOn (fun p => approx J (p.1, b0vOfV n p.2))
        (fun p => approx I (p.1, b0vOfV n p.2)) S := by
      rintro _ ⟨p, hp, rfl⟩
      have hv : b0vOfV n (b0Vchart n p.2) = p.2 := b0vOfV_b0Vchart hn hp.2.2.2
      simp only [toUV, hv, approx, phiA]
      congr 1
      apply intervalIntegral.integral_congr
      intro v hV
      have hpCurve : vCurve (b0c n) Λ p.1 ≤ p.2 := by
        rw [← B0ChainA.hyp51_frozen_curve hn]
        exact hp.2.2.1
      rw [uIcc_of_le hpCurve] at hV
      have hv₀ := hV.2.trans_lt hp.2.2.2
      let w := uCurve (b0c n) Λ v
      have hw : w < 0 := SmallB151.uCurve_neg hΛ.ne hv₀.ne
      have hWCurve : b0vC n Λ w = v := by
        rw [B0ChainA.hyp51_frozen_curve hn]
        exact SmallB151.vCurve_uCurve (sq_pos_of_pos (b0Par_c_pos n hn)).ne' hΛ.ne hv₀.le
      have hVC (x : ℝ) : b0vC n Λ x = -(b0K n Λ * |x| ^ (b0c n ^ 2 + 2)) := by
        unfold b0vC
        ring
      have hmono : StrictMonoOn (b0vC n Λ) (Iic 0) := by
        rw [funext hVC]
        exact SmallB151.strictMonoOn_negPow (b0K_pos n hΛ) (by positivity)
      have hpw : p.1 ≤ w := (hmono.le_iff_le hp.2.1.le hw.le).mp (by
        rw [hWCurve, B0ChainA.hyp51_frozen_curve hn]
        exact hV.1)
      have hPoint : (w, v) ∈ J :=
        ⟨hp.1.trans hpw, hw, (hShape w ⟨hbs.le.trans (hp.1.trans hpw), hw⟩).le.trans_eq hWCurve,
          hWCurve.ge⟩
      have hφd := ((hSolA.2.1 1).2.2.differentiableOn (by norm_num)).mono hID
      have hrd := ((hSolA.2.1 1).2.1.differentiableOn (by norm_num)).mono hID
      simp only [thetaA, θ]
      change _ * partialV J φP (w, v) / partialV J rP (w, v) * _ * _ / _ = _
      rw [Model2.partialV_subset hIJ hJ hPoint (hφd _ (hIJ hPoint)),
        Model2.partialV_subset hIJ hJ hPoint (hrd _ (hIJ hPoint))]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hpS : p ∈ S := hp
      obtain ⟨hApproxA, hEnergy⟩ := hII.2.2.1 p (hAB (hSB hpS))
      have hpR : p ∈ regionIIV n (b0c n) Λ s := hcm.1 ▸ hpS
      have haR : p ∈ regionIIV n (b0c n) Λ a :=
        (B0ChainA.hyp51_frozen_chart hn Λ a).1 ▸ hAB (hSB hpS)
      have hRect : regionIIRect n (b0c n) Λ s p.1 p.2 =
          regionIIRect n (b0c n) Λ a p.1 p.2 := by
        rw [SmallB151.regionIIRect_eq hn₁ hΛ.ne hpR, SmallB151.regionIIRect_eq hn₁ hΛ.ne haR]
      have hApproxP := hApprox hpS
      refine ⟨?_, ?_⟩
      · change |approx J (p.1, b0vOfV n p.2) + _ - _| ≤ _
        change approx J (p.1, b0vOfV n p.2) = approx I (p.1, b0vOfV n p.2) at hApproxP
        rw [hApproxP]
        exact hApproxA
      · let E := regionIIRect n (b0c n) Λ s p.1 p.2
        let ψ (D : Set (ℝ × ℝ)) (q : ℝ × ℝ) :=
          φ q - approx D (q.1, b0vOfV n q.2)
        have hψ : EqOn (ψ J) (ψ I) E := by
          intro q hq
          have hqR : q ∈ regionIIV n (b0c n) Λ s := hq.1
          have hqS : q ∈ toUV n '' B0.regionII n Λ s := hcm.1.symm ▸ hqR
          exact congrArg (φ q - ·) (hApprox hqS)
        rw [← hRect] at hEnergy
        change (∫ W in b0VC n Λ p.1..p.2, (partialV E (ψ J) (p.1, W))^2) +
          (∫ u' in p.1..uCurve (b0c n) Λ (b0vOfV n p.2), ∫ W in b0VC n Λ u'..p.2,
            |u'|⁻¹ * (partialV E (ψ J) (u', W))^2) ≤ _
        have hVCp : b0VC n Λ p.1 ≤ p.2 := by
          rw [hcm.2]
          exact ((SmallB151.regionIIV_iff hn₁ _ _ _ p).1 hpR).2.2.1
        rcases hVCp.eq_or_lt with he | hlt
        · have hu : uCurve (b0c n) Λ (b0vOfV n p.2) = p.1 := by
            rw [← he, b0VC, b0vOfV_b0Vchart hn
              (b0vC_neg n hΛ ((SmallB151.regionIIV_iff hn₁ _ _ _ p).1 hpR).2.1),
              B0ChainA.hyp51_frozen_curve hn]
            exact Riid288.uCurve_vCurve (sq_pos_of_pos (b0Par_c_pos n hn)) hΛ
              ((SmallB151.regionIIV_iff hn₁ _ _ _ p).1 hpR).2.1
          rw [hu]
          simp only [← he, intervalIntegral.integral_same, add_zero]
          positivity
        · have hGeom := SmallB151.regionIIRect_geometry hn (b0c_sq_eq n hn) hΛ hpR
            (hcm.2 p.1 ▸ hlt)
          have hFirst : (∫ W in b0VC n Λ p.1..p.2, (partialV E (ψ J) (p.1, W))^2) =
              ∫ W in b0VC n Λ p.1..p.2, (partialV E (ψ I) (p.1, W))^2 := by
            apply intervalIntegral.integral_congr
            intro W hW
            rw [hcm.2] at hW
            have heq := DoubleNull.partialV_congr hψ (hGeom.2.2.2.1 W hW p.1 left_mem_uIcc)
            exact congrArg (· ^ 2) heq
          have hSecond : (∫ u' in p.1..uCurve (b0c n) Λ (b0vOfV n p.2),
                ∫ W in b0VC n Λ u'..p.2, |u'|⁻¹ * (partialV E (ψ J) (u', W))^2) =
              ∫ u' in p.1..uCurve (b0c n) Λ (b0vOfV n p.2),
                ∫ W in b0VC n Λ u'..p.2, |u'|⁻¹ * (partialV E (ψ I) (u', W))^2 := by
            apply intervalIntegral.integral_congr
            intro u hu
            rw [b0vOfV_eq_neg_pow] at hu
            apply intervalIntegral.integral_congr
            intro W hW
            rw [hcm.2] at hW
            have heq := DoubleNull.partialV_congr hψ (hGeom.2.2.2.2 u hu W hW)
            exact congrArg (fun x => |u|⁻¹ * x ^ 2) heq
          rw [hFirst, hSecond]
          exact hEnergy
    · intro u _
      simp only [phiA, intervalIntegral.integral_same, add_zero, ← B0ChainA.hyp51_frozen_curve hn]

/-- A single incoming threshold makes every later covering cone a standing
background for the negative branch, on the original width and fields. The
coefficient in the BN estimates is the one determined by the radius trace. -/
theorem admissible_cone (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U ∈ Ioo (0 : ℝ) 1, ∀ {a u₁ V₀ κ CE CI : ℝ},
      a ∈ Ico (-U) 0 → u₁ ∈ Ioo a 0 → 0 < V₀ →
      ∀ {Ω r φ : ℝ × ℝ → ℝ}, IsB0Background n Λ κ CE CI a V₀ Ω r φ →
        κ = kappaLN n (b0c n) Λ ∧
        IsB0Background n Λ (kappaLN n (b0c n) Λ) CE CI u₁ V₀ Ω r φ := by
  obtain ⟨U, hU, hU₁, hCurve⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  refine ⟨U / 2, ⟨half_pos hU, by linarith⟩, ?_⟩
  intro a u₁ V₀ κ CE CI ha hu₁ hV₀ Ω r φ hBg
  have hBound {s : ℝ} (hs : s ∈ Ico a 0) : |s| ≤ U := by
    rw [abs_of_neg hs.2]
    linarith only [ha.1, hs.1, hU]
  have hShape (s : ℝ) (hs : s ∈ Ico a 0) : s < b0vC n Λ s := by
    have h := mul_lt_mul_of_pos_right (hCurve s (hBound hs)) (abs_pos.mpr hs.2.ne)
    have hPow : |s| ^ (b0c n ^ 2 + 2) = |s| ^ (b0c n ^ 2 + 1) * |s| := by
      rw [show b0c n ^ 2 + 2 = (b0c n ^ 2 + 1) + 1 by ring,
        Real.rpow_add (abs_pos.mpr hs.2.ne), Real.rpow_one]
    unfold b0vC
    rw [hPow]
    nlinarith only [h, abs_of_neg hs.2]
  have hRestricted := restrict_incoming hn hΛ (a := a) le_rfl
    hu₁.1 hu₁.2 hV₀ hShape (hCurve u₁ (hBound ⟨hu₁.1.le, hu₁.2⟩)) hBg
  have hκ := background_coefficient hn hΛ ha.2 hV₀ hBg
  exact ⟨hκ, hκ ▸ hRestricted⟩

end CriticalCollapse.Cond.NegativeCut
