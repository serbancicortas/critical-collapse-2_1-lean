module

public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.CextO.Forward
public import CriticalCollapse.Proofs.Elem.BN01
import CriticalCollapse.Proofs.FrontierCut.RestrictExterior
import CriticalCollapse.Proofs.B0Univ.Background
import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
import CriticalCollapse.Proofs.CovRootA.JetRestriction
import CriticalCollapse.Proofs.CovRootA.RegionIInterior
import CriticalCollapse.Proofs.CextO.Locality
import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
import CriticalCollapse.Proofs.B0ChainC.PositiveWithin
import CriticalCollapse.Proofs.C3Fwd.AreaFamilyOnBackground
import CriticalCollapse.Proofs.Cxt273.Continuation
import CriticalCollapse.Proofs.BnChainE.PrescribedMassGap
import CriticalCollapse.Proofs.MgEndA.RadiusBase
import CriticalCollapse.Proofs.Mga268.Maximal

@[expose] public section

namespace CriticalCollapse.Cond.BNThm

open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem FrontierBP C3Fwd CextO
open scoped ContDiff

set_option autoImplicit false

-- Incoming restriction and the classical upgrade follow the source proofs in
-- CondCOV_ROOT/BackgroundIncoming.lean and CondCOV_ROOT/ForwardRegularity.lean.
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
private theorem restrictIncomingBackground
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

/-- On the supplied standing background, the Region II and exterior trace
estimates give the area-radius Hölder bound for classical continuation. -/
private theorem classicalOnLateBackground
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (CI : ℝ) (hCI : 0 < CI) :
    ∃ U > 0, ∀ {a W κ CE : ℝ}, |a| ≤ U → a < 0 → 0 < W →
    ∀ {Ω r φ : ℝ × ℝ → ℝ}, IsB0Background n Λ κ CE CI a W Ω r φ →
    ∀ ε > 0, uEps ε ∈ Ico a 0 →
      let R := forwardRadius r W ε
      let d := forwardDatum n r φ W ε
      ∀ ΩF rF φF, IsDevelopment 2 Λ R d (domainOfDependence R) ΩF rF φF →
        IsDevelopment 3 Λ R d (domainOfDependence R) ΩF rF φF := by
  obtain ⟨UI, E, hUI, hE, hIntegral⟩ := h4Area_regionIIIntegral_for_source_rows n hn Λ hΛ CI hCI
  obtain ⟨A, hA, hJet⟩ := h4Area_matchingCurveJet n hn Λ hΛ
  let hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) hc.1 hc.2
  have hUF : 0 < UF := (R1fu287.r1fU Λ hΛ (b0c n) hc.1 hc.2).2.2.2.2.1
  let P := b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))
  have hP : 0 < P := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  refine ⟨min UI (min UF (min 1 (P / 2))),
    lt_min hUI (lt_min hUF (lt_min zero_lt_one (half_pos hP))), ?_⟩
  intro a W κ CE hSize ha hW Ω r φ hBg
  have hUIa : |a| ≤ UI := hSize.trans (min_le_left _ _)
  have hRest : |a| ≤ min UF (min 1 (P / 2)) := hSize.trans (min_le_right _ _)
  have hUFLo : a ∈ Ico (-UF) 0 := by
    have h := hRest.trans (min_le_left _ _)
    rw [abs_of_neg ha] at h
    exact ⟨by linarith only [h], ha⟩
  have hSmall : |a| ≤ 1 := (hRest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hHalf : |a| ≤ P / 2 := (hRest.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hShape := (b0Par_P1 n hn hΛ ha).2 (hHalf.trans_lt (by linarith only [hP]))
  obtain ⟨hSol, _, hExt, hPos, _, _, _, hRegionII, hExterior⟩ := hBg
  obtain ⟨hSol5, hDpos, hInit⟩ := hJet a hUFLo W hW Ω r φ hSol
  have hSol4 := Trans.isDoubleNullSolution_of_le hSol5 (by norm_num : 2 ≤ 4) (by norm_num)
  have hInt := hIntegral a hUIa ha Ω r φ hSol4 hDpos hRegionII.1
    (fun p hp => ⟨(hRegionII.2.1 p hp).1, (hRegionII.2.1 p hp).2.1⟩)
  have hRight := h4Area_exteriorFourth_for_source_rows hn ha hW hSol.1
    (fun p hp => ⟨(hPos.2 p hp).1, (hPos.2 p hp).2.1⟩) hExterior
  intro ε hε hu R d ΩF rF φF hF
  let u := uEps ε
  have hn₁ : 1 ≤ n := by omega
  have huSmall : |u| ≤ 1 := by
    rw [abs_of_neg ha] at hSmall
    rw [abs_of_neg hu.2]
    linarith only [hu.1, hSmall]
  have hr₀ : 0 < r (u, 0) := by
    obtain ⟨_, hLower, hPositive⟩ := hPos.2 (u, 0) ⟨hu.1, hu.2, le_rfl, hW.le⟩
    exact hPositive.trans_le hLower
  have hLeft := h4Area_regionIIFourth_on_cone hn hΛ hW hu huSmall (hShape u hu)
    hUF (hUFLo.1.trans hu.1) hA.le hE.le hSol.1 hSol5 hDpos hr₀ hInit
    (fun V hV => hInt (u, V) ((reg41_region_iff hn₁ hΛ).2 ⟨hu.1, hu.2, hV.1, hV.2⟩))
  have hData := h4Area_transfer_on_source_cone hn hΛ ha hW hε hu (hShape u hu)
    hSol hExt hLeft (hRight u hu)
  obtain ⟨hReg, K, hK⟩ := hData.2.2.1
  exact Cxt273.classicalContinuation Λ hΛ R d hReg _ (forwardHolderExponent_gt_half n) K hK
    ΩF rF φF hF

/-- Move the auxiliary incoming boundary towards zero before applying the
full-width forward result. This restriction leaves the terminal cone datum
on the same standing fields and at the same outgoing width. -/
theorem forwardClassical
    {n : ℕ} (hn : 4 ≤ n) {Λ κ CE CI a V₀ : ℝ} (hΛ : Λ < 0)
    (ha : a < 0) (hV₀ : 0 < V₀) {Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ CE CI a V₀ Ω r φ) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      uEps ε ∈ Ico a 0 ∧ ∃ ΩF rF φF,
        IsDevelopment 3 Λ (forwardRadius r V₀ ε) (forwardDatum n r φ V₀ ε)
          (domainOfDependence (forwardRadius r V₀ ε)) ΩF rF φF := by
  have hκ : 0 < κ := by
    have hz := (hBg.2.2.1 (a, 0) ⟨le_rfl, ha, le_rfl, hV₀.le⟩).2
    have h := pos_of_mul_pos_left hz (by positivity)
    linarith only [h]
  obtain ⟨UM, hUM, hMass⟩ := BnChainE.mgApp_prescribed_background n hn Λ hΛ κ CE
    hκ hBg.2.2.2.2.2.2.1
  obtain ⟨UC, hUC, hClassical⟩ := classicalOnLateBackground n hn Λ hΛ CI
    hBg.2.2.2.2.2.1
  let U := min UM UC
  have hU : 0 < U := lt_min hUM hUC
  let P := b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))
  have hP : 0 < P := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  obtain ⟨b, hbLower, hb⟩ := exists_between
    (max_lt ha (max_lt (neg_lt_zero.mpr hU) (neg_lt_zero.mpr hP)))
  let s := b / 2
  have hbs : b < s := by dsimp [s]; linarith only [hb]
  have hs : s < 0 := div_neg_of_neg_of_pos hb (by norm_num)
  have hab : a ≤ b := (le_max_left _ _).trans hbLower.le
  have hbP : -P < b := ((le_max_right (-U) (-P)).trans (le_max_right a _)).trans_lt hbLower
  have hShape : ∀ u ∈ Ico b 0, u < b0vC n Λ u :=
    (b0Par_P1 n hn hΛ hb).mpr (by rw [abs_of_neg hb]; linarith only [hbP])
  have hP1 : b0K n Λ * |s| ^ (b0c n ^ 2 + 1) < 1 := by
    have h := hShape s ⟨hbs.le, hs⟩
    have hsPow : |s| ^ (b0c n ^ 2 + 2) = |s| ^ (b0c n ^ 2 + 1) * |s| := by
      rw [show b0c n ^ 2 + 2 = (b0c n ^ 2 + 1) + 1 by ring,
        Real.rpow_add (abs_pos.mpr hs.ne), Real.rpow_one]
    have hsAbs : |s| = -s := abs_of_neg hs
    unfold b0vC at h
    rw [hsPow] at h
    by_contra! hle
    have hProduct := mul_le_mul_of_nonneg_right hle (abs_nonneg s)
    nlinarith only [h, hProduct, hsAbs]
  have hBgS := restrictIncomingBackground hn hΛ hab hbs hs hV₀ hShape hP1 hBg
  have hbU : -U < b := ((le_max_left (-U) (-P)).trans (le_max_right a _)).trans_lt hbLower
  have hsSmall : |s| ≤ U := by
    rw [abs_of_neg hs]
    linarith only [hbU, hbs]
  obtain ⟨δ, hδ, hData⟩ := hMass s V₀ hs hV₀ (hsSmall.trans (min_le_left _ _)) Ω r φ
    hBgS.1 hBgS.2.2.1 hBgS.2.2.2.2.2.2.2.2
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  obtain ⟨hu, hDatum, _, _, hDomain⟩ := hData ε hε
  have hRadius := (MgEndA.mgAppData_radiusV_of_inputs hn hΛ hs hV₀ hBgS.1 hBgS.2.2.1
    hε.1 hu).2.2.2.2.1
  obtain ⟨D, ΩF, rF, φF, hMax, _⟩ := Mga268.gtMax2_exists_unique hΛ hRadius (Or.inl hDatum)
  rw [hDomain D ΩF rF φF hMax] at hMax
  exact ⟨⟨hab.trans (hbs.le.trans hu.1), hu.2⟩, ΩF, rF, φF,
    hClassical (hsSmall.trans (min_le_right _ _)) hs hV₀ hBgS ε hε.1 hu ΩF rF φF hMax.1⟩

end CriticalCollapse.Cond.BNThm
