module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.RrChainC.FirstStripComparison
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility

@[expose] public section
namespace CriticalCollapse.FrontierRR
open Set Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainA RrChainB RrChainC
  RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211

/-- Graph node RR-64-B-W (RR-64-B §§1.3, 4.1–4.3).
The fixed-outgoing segment, weight comparisons and radius derivative ratio
hold on the first strip of the development with the prescribed Region I
centre data and outgoing trace. The bounds are uniform in the loss parameter. -/
theorem rr64bW_sourceContract {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ eta ∈ Ioc (0 : ℝ) ((6*(n : ℝ)-1)/(160*(n : ℝ)^2)),
    ∃ U > 0, U ≤ 1 ∧ ∃ epsR > 0, epsR ≤ 1/16 ∧
      ∃ cW > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
      ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
          (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
            ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
            ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
          ∀ u ∈ Ico uIn 0,
            rb (u,b0VGamma n u) = 0 ∧
            hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
            φb (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
            partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
              (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      ∀ eps ∈ Ioo (0 : ℝ) (min epsR (eps1 uIn)), uIn ≤ uEps eps →
      let c := b0c n
      let t := uEps eps
      let X := vCurveEps c Λ eps t
      let a₀ := phiCenterLog (cEps c eps)
      ∃ (η : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm ∧
      ∃ dev : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
        (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
        IsMaximalBackwardDevelopment dev ∧
      let I := regionIEps uIn t c Λ eps
      let S := firstStrip c Λ uIn eps
      let Ω := dev.lapse
      let r := dev.radius
      let φ := dev.scalar
      UniqueDiffOn ℝ I ∧ I ⊆ dev.domain ∧
      HasCenterData I a₀ Ω r φ ∧
      (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
        φ (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
      kM uIn t X ⊆ dev.domain ∧ S ⊆ dev.domain ∧
      IsDoubleNullSolution 3 Λ S Ω r φ ∧
      ∀ p ∈ S,
        let b := inverseEpsilonCurve c Λ eps p.2
        let X := |p.1|^(c^2+2)
        let Y := |p.2|^(c^2)
        let Xe := |p.1|^((cEps c eps)^2+2)
        let Ye := |p.2|^((cEps c eps)^2)
        (∀ s ∈ Icc p.1 b,
          let Xp := |s|^(c^2+2)
          let Xpe := |s|^((cEps c eps)^2+2)
          let ratio := partialV S r (s,p.2)/partialV S r p
          let weight := ratio^2*|Λ| *(Ω (s,p.2)/
            partialV S r (s,p.2))*r (s,p.2)
          (s,p.2) ∈ S ∧
          cW*((Xp+Y)*Xp/((X+Y)^2*|s|)) ≤ weight ∧
          weight ≤ C*((Xp+Y)*Xp/((X+Y)^2*|s|)) ∧
          cW*((Xpe+Ye)*Xpe/((Xe+Ye)^2*|s|)) ≤ weight ∧
          weight ≤ C*((Xpe+Ye)*Xpe/((Xe+Ye)^2*|s|)) ∧
          C⁻¹*(Xp+Y)/(X+Y) ≤ ratio ∧ ratio ≤ 1 ∧
          (Y ≤ Xp → weight ≤ 4*C*Xp^2/(X^2*|s|)) ∧
          weight ≤ C*Xp/((X+Y)*|s|)) ∧
        C⁻¹*Y/(X+Y) ≤ partialV S r (b,p.2)/partialV S r p ∧
        partialV S r (b,p.2)/partialV S r p ≤ 1 := by
  obtain ⟨U₀,hU₀,e₀,he₀,he₀le,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,
    C₀,hC₀,B₀,hB₀,J₀,hJ₀,HB1⟩ := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let M := max 4 (max lo⁻¹ hi)
  let B := 2*(n : ℝ)*M
  have hM : 4 ≤ M := le_max_left _ _
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨U₁,hU₁,hU₁le,e₁,he₁,he₁le,HW⟩ := rr64bW_uniformActualSegment hn hΛ hB
  let δ := (4*(1+Cr))⁻¹
  let U := min (min U₀ U₁) δ
  let e := min e₀ e₁
  let C := max (256*B^2) (65536*|Λ| * B^6)
  have hU : 0 < U := lt_min (lt_min hU₀ hU₁) (by dsimp [δ]; positivity)
  have hU₀' : U ≤ U₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hU₁' : U ≤ U₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hC : 0 < C := (by positivity : (0 : ℝ) < 256*B^2).trans_le (le_max_left _ _)
  have hΛAbs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  intro _ _
  refine ⟨U,hU,hU₁'.trans hU₁le,e,lt_min he₀ he₁,(min_le_right _ _).trans he₁le,
    |Λ|/(65536*B^6),by positivity,C,hC,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hBg eps he _ c t X a₀
  have hCenter := (NonColl.nonCollapsingDataDefinition_smoothPaperBackground
    hn hΛ hu.2 hV0 hBg).2
  have hCut : uIn ∈ Ico (-U₀) 0 := ⟨(neg_le_neg hU₀').trans hu.1,hu.2⟩
  have heCut : eps ∈ Ioo (0 : ℝ) (min e₀ (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  obtain ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,hPower,hRows,
    hRad,hMetric,hPoint,hChart⟩ := HB1 uIn hCut V0 hV0 Ωb rb φb hBg.1 hCenter eps heCut
  refine ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,?_⟩
  let S := firstStrip c Λ uIn eps
  let Ω := dev.lapse
  let r := dev.radius
  let a := (cEps c eps)^2
  let m := firstStripIndex c eps
  let F := fun p : ℝ × ℝ => (p.1, negativePowerChart (1-a) p.2)
  let w := fun q : ℝ × ℝ => (q.1, negativePowerChart (1-a)⁻¹ q.2)
  let L := fun q => Ω (w q)/((1-a)*(-(w q).2)^((1-a)-1))
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have he₁' : eps ≤ e₁ := he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have he16 := he₁'.trans he₁le
  have hm := rr64bW_indexBounds hn hc he.1.le he16
  have hexp : 1/(2*m) = 1-a := firstStripPower_exponent hm.2.2
  have hmpos : 0 < 2*m := zero_lt_one.trans_le hm.1
  have hshift := rrP_parameterShifts (rrP_sourceParameterBounds hn hc).1
    (rrP_sourceParameterBounds hn hc).2 he.1.le he16
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith [hshift.2.2.2.1])
  have hMlo : M⁻¹ ≤ lo := by
    have h : lo⁻¹ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    simpa using inv_anti₀ (inv_pos.mpr hlo) h
  have hhiM : hi ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hδ : Cr*δ ≤ 1/4 := by
    dsimp only [δ]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).2 (by ring_nf; linarith)
  have hfirst : ∀ q ∈ S,
      let Xe := |q.1|^(a+2)
      let Ye := |q.2|^a
      (Xe+Ye)/(B*Ye) ≤ partialV S r q ∧ partialV S r q ≤ B*(Xe+Ye)/Ye ∧
      Xe/(B*(Xe+Ye)*|q.1|^2) ≤ Ω q/partialV S r q ∧
      Ω q/partialV S r q ≤ B*Xe/((Xe+Ye)*|q.1|^2) ∧
      |q.1|/B ≤ r q ∧ r q ≤ B*|q.1| := by
    intro q hq
    have hqU : q.1 < 0 := hq.1.2.1.trans_lt (uEps_neg he.1)
    have hqV : q.2 < 0 := firstStrip_negativeOutgoing hΛ he.1 hd q hq
    have hX : 0 < |q.1| := abs_pos.mpr hqU.ne
    have hY : 0 < |q.2|^a := Real.rpow_pos_of_pos (abs_pos.mpr hqV.ne) _
    have hsmall : |q.1| ≤ δ := by
      rw [abs_of_neg hqU]
      linarith [hq.1.1,hu.1,min_le_right (min U₀ U₁) δ]
    have hx₁ : |q.1| ≤ 1 := hsmall.trans (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 4*(1+Cr)))
    have hxpow : |q.1|^(a+1) ≤ |q.1| := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hX hx₁ (show 1 ≤ a+1 from le_add_of_nonneg_left (sq_nonneg _))
    have herr := (hRows q hq).2.2.2.2.1
    change |r q-|q.1|/2| ≤ Cr*|q.1|^(a+2) at herr
    have herr' : |r q-|q.1|/2| ≤ |q.1|/4 := calc
      _ ≤ Cr*|q.1|^(a+2) := herr
      _ = (Cr*|q.1|^(a+1))*|q.1| := by
        rw [mul_assoc, ← Real.rpow_add_one hX.ne', show a+1+1=a+2 by ring]
      _ ≤ ((1:ℝ)/4)*|q.1| := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hxpow.trans hsmall) hCr.le).trans hδ) hX.le
      _ = _ := by ring
    have hrl : M⁻¹* |q.1| ≤ r q := by
      have hInv : M⁻¹ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hM
      have hprod := mul_le_mul_of_nonneg_right hInv hX.le
      linarith [(abs_le.mp herr').1]
    have hrh : r q ≤ M*|q.1| := by
      have hprod := mul_le_mul_of_nonneg_right hM hX.le
      linarith [(abs_le.mp herr').2]
    have hw : w (F q) = q := by
      change (q.1,negativePowerChart (1-a)⁻¹ (negativePowerChart (1-a) q.2)) = q
      rw [negativePowerChart_inverse (p := 1-a) (sub_pos.mpr hm.2.2).ne' hqV]
    have hFq : (F q).2 = firstStripPowerV c eps q.2 := by
      change -(-q.2)^(1-a) = -|q.2|^(1/(2*m))
      rw [abs_of_neg hqV,hexp]
    have hqPow : |(F q).2|^(2*m-1) = |q.2|^a := by
      rw [hFq]
      exact rr64bW_powerChartWeight hm.2.2
    have hD : partialV (F '' S) (r ∘ w) (F q) = (2*m*|q.2|^a)*partialV S r q :=
      (firstStripPower_partials (f := r) hΛ he.1 hd hm.2.2 hStrip q hq
        (hStrip.2.2.2.1.differentiableOn (by norm_num) q hq)).2
    have hL : L (F q) = (2*m*|q.2|^a)*Ω q := by
      dsimp only [L]
      rw [hw,div_eq_mul_inv,mul_comm]
      congr 1
      rw [← abs_of_neg hqV]
      have H := firstStripPower_reciprocalJacobian (v := q.2) hm.2.2
      change 2*m*|q.2|^a = ((1/(2*m))*|q.2|^(1/(2*m)-1))⁻¹ at H
      rw [hexp] at H
      exact H.symm
    have hQ : L (F q)/partialV (F '' S) (r ∘ w) (F q) = Ω q/partialV S r q := by
      rw [hL,hD,mul_div_mul_left _ _ (mul_pos hmpos hY).ne']
    have hrow := hMetric (F q) ⟨q,hq,rfl⟩
    change (lo*((|(F q).2|^(2*m-1)*|q.1|^(-a)+|q.1|^(2:ℝ))⁻¹) ≤
        L (F q)/partialV (F '' S) (r ∘ w) (F q) ∧
        L (F q)/partialV (F '' S) (r ∘ w) (F q) ≤
        hi*((|(F q).2|^(2*m-1)*|q.1|^(-a)+|q.1|^(2:ℝ))⁻¹)) ∧
      (lo*(|q.1|^(a+2)+|(F q).2|^(2*m-1)) ≤ partialV (F '' S) (r ∘ w) (F q) ∧
        partialV (F '' S) (r ∘ w) (F q) ≤ hi*(|q.1|^(a+2)+|(F q).2|^(2*m-1))) ∧ _ at hrow
    rw [hQ,hD,hqPow,add_comm (|q.2|^a*|q.1|^(-a)),Real.rpow_two] at hrow
    obtain ⟨⟨hg₀,hg₁⟩,⟨hv₀,hv₁⟩,_⟩ := hrow
    exact rr64bW_fromPowerC0 hnR (by linarith : 1 ≤ M) hm.1 hm.2.1 hX hY hrl hrh
      ((mul_le_mul_of_nonneg_right hMlo (by positivity)).trans hg₀)
      (hg₁.trans (mul_le_mul_of_nonneg_right hhiM (by positivity)))
      ((mul_le_mul_of_nonneg_right hMlo (by positivity)).trans hv₀)
      (hv₁.trans (mul_le_mul_of_nonneg_right hhiM (by positivity)))
  intro p hp
  have HWp := HW c eps uIn hc he.1 he₁' ((neg_le_neg hU₁').trans hu.1)
    Ω r dev.scalar hStrip hfirst p hp
  dsimp only at HWp ⊢
  have huP : p.1 < 0 := hp.1.2.1.trans_lt (uEps_neg he.1)
  have hvP : p.2 < 0 := firstStrip_negativeOutgoing hΛ he.1 hd p hp
  have hY : 0 < |p.2|^(c^2) := Real.rpow_pos_of_pos (abs_pos.mpr hvP.ne) _
  have hX : 0 < |p.1|^(c^2+2) := Real.rpow_pos_of_pos (abs_pos.mpr huP.ne) _
  have hCw : 65536*|Λ| * B^6 ≤ C := le_max_right _ _
  have hCr' : 256*B^2 ≤ C := le_max_left _ _
  have hratio : C⁻¹ ≤ (256*B^2)⁻¹ := inv_anti₀ (by positivity) hCr'
  have hratio' : ∀ z y : ℝ, 0 ≤ z → 0 < y →
      C⁻¹*z/y ≤ z/(256*B^2*y) := by
    intro z y hz hy
    calc
      C⁻¹*z/y ≤ (256*B^2)⁻¹*z/y := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hratio hz) hy.le
      _ = _ := by ring
  refine ⟨?_,?_,HWp.2.2⟩
  · intro s hs
    have hs₀ : s < 0 := hs.2.trans_lt (rr64bW_inverseCurve hΛ hd hvP).1
    obtain ⟨hseg,hlo,hhi,w0,w1,we0,we1,ws,wg⟩ := HWp.1 s hs
    refine ⟨hseg,w0,?_,we0,?_,(hratio' _ _ (by positivity) (by positivity)).trans hlo,
      hhi,?_,?_⟩
    · exact w1.trans (mul_le_mul_of_nonneg_right hCw (by positivity))
    · exact we1.trans (mul_le_mul_of_nonneg_right hCw (by positivity))
    · intro hdom
      exact (ws hdom).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCw (by norm_num))
          (sq_nonneg _)) (by positivity))
    · exact wg.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCw (by positivity)) (by positivity))
  · exact (hratio' _ _ (by positivity) (by positivity)).trans HWp.2.1

end CriticalCollapse.FrontierRR
