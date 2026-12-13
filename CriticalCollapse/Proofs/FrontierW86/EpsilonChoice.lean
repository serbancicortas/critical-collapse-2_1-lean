module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete
public import CriticalCollapse.Proofs.B0ChainA.Ninth.ExteriorComplete
public import CriticalCollapse.Proofs.FrontierMG.GammaUniversal
public import CriticalCollapse.Proofs.FrontierMG.Gamma
public import CriticalCollapse.Proofs.FrontierW84.MassConstant
public import CriticalCollapse.Proofs.Mgapp295.Epsilon
public import CriticalCollapse.Proofs.BnChainA.PhysicalGammaExterior

@[expose] public section
namespace CriticalCollapse.FrontierW86

open Set Filter Topology B0 B0x287 CextO DoubleNull Elem P51x289
open scoped ContDiff

/-- Graph node MG-APP#eps1-choice.
After fixing the paper's initial and exterior labels, the three source
conditions have a greatest positive open-prefix threshold at most one,
uniform over the standing realizations of the prescribed background.
The exterior gamma expansion holds throughout this prefix by the landed
exterior estimate, so recording it also gives the endpoint witness. -/
theorem mgApp_eps1Choice_sourceLimit (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar C : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < C ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar,
    ∃ ε₁ > 0,
    IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
      |uEps ε| < |uIn| ∧ C * |uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        FrontierBP.IsB0Solution n Λ uIn V₀ Ω r φ →
      let κ := kappaLN n (b0c n) Λ
      (∀ p ∈ regionExt uIn V₀,
        κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V₀) r p ∧
        0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) →
      ∀ C_H : ℝ, ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
        B.domain = toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn →
        EqOn B.lapse Ω B.domain → EqOn B.radius r B.domain → EqOn B.scalar φ B.domain →
      ∀ F : ExteriorAuxiliaryFamily B V₀,
        localCkLimit 3 uIn V₀ F.lapse Ω →
        localCkLimit 4 uIn V₀ F.radius r →
        localCkLimit 3 uIn V₀ F.scalar φ →
      let g := MgEndA.physicalGamma (b0P n uIn V₀) Ω r (uEps ε,V₀)
      |MgEndA.radiusError r V₀ ε| ≤ 1/100 ∧
      16 * ((2:ℝ)^(ε*(2-ε)) * g^(-ε*(2-ε))) ≤ 129/100 ∧
      ∃ η : ℝ, g = (4*(b0c n^2+2)/|Λ|) * |uEps ε|^(-2:ℝ) * (1+η) ∧
        |η| ≤ C * |uEps ε|^(2-b0alpha n)} ε₁ ∧
    (∀ ε ∈ Ioo 0 ε₁, uEps ε ∈ Ioo uIn 0 ∧
      MapsTo (fun V => (uEps ε,V)) (forwardConeInterval n V₀ ε) (b0P n uIn V₀)) := by
  obtain ⟨UC, VC, eC, CR, _, L, hUC, hVC, heC, _, _, hL, _, _, hC⟩ :=
    FrontierW84.mgAppMass_constantEstimate n hn Λ hΛ
  obtain ⟨UG, VG, C, hUG, hVG, hCG, hG⟩ := FrontierMG.gammaBackgroundExterior n hn Λ hΛ
  let U := min UC UG
  let V := min VC VG
  refine ⟨U,V,C,lt_min hUC hUG,lt_min hVC hVG,hCG,?_⟩
  intro uIn hu V₀ hV
  have hC' := hC uIn ⟨(neg_le_neg (min_le_left UC UG)).trans hu.1,hu.2⟩
    V₀ ⟨hV.1,hV.2.trans (min_le_left VC VG)⟩
  have hG' := hG uIn ⟨(neg_le_neg (min_le_right UC UG)).trans hu.1,hu.2⟩
    V₀ ⟨hV.1,hV.2.trans (min_le_right VC VG)⟩
  have huZero : Tendsto (fun ε : ℝ => |uEps ε|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero] using (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).abs
  have hΓZero : Tendsto (fun ε : ℝ => C * |uEps ε|^(2-b0alpha n)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (b0Par_two_sub_alpha n hn).2.1.ne',mul_zero] using
      (huZero.rpow_const (Or.inr (b0Par_two_sub_alpha n hn).2.1.le)).const_mul C
  have hpowR : 0 < b0c n^2+1 := by positivity
  have hRadiusZero : Tendsto (fun ε : ℝ => CR * |uEps ε|^(b0c n^2+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hpowR.ne',mul_zero] using
      (huZero.rpow_const (Or.inr hpowR.le)).const_mul CR
  have hb : 0 < (29/100:ℝ)/L := div_pos (by norm_num) hL
  have hlabels {ε : ℝ} (he : 0 < ε) (ha : |uEps ε| < |uIn|) : uEps ε ∈ Ioo uIn 0 := by
    have hneg := uEps_neg he
    rw [abs_of_neg hneg,abs_of_neg hu.2] at ha
    exact ⟨by linarith only [ha], hneg⟩
  suffices h : ∃ t : ℝ, 0 < t ∧ IsGreatest _ t by
    obtain ⟨e,he,hgreat⟩ := h
    refine ⟨e,he,hgreat,?_⟩
    intro ε hε
    have hlabel := hlabels hε.1 (hgreat.1.2 ε hε).1
    exact ⟨hlabel,fun V hV => ⟨hlabel.1.le,hlabel.2,hV.1,hV.2⟩⟩
  apply Mgapp295.mgApp_eps1_largest_of_eventually
  filter_upwards [Ioo_mem_nhdsGT heC,Ioo_mem_nhdsGT hb,
    huZero.eventually (eventually_lt_nhds (abs_pos.mpr hu.2.ne)),
    hΓZero.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/100)),
    hRadiusZero.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/100))]
    with ε he hbε hLabel hGamma hRadius
  refine ⟨hLabel,hGamma.le,?_⟩
  intro Ω r φ hBg κ hExt CH B hBD hBO hBR hBF F hOL hRL hFL g
  have huε := hlabels he.1 hLabel
  obtain ⟨ηR, _, hR, hηR, _, _, _, _, _, _, _, hfactor, _⟩ :=
    hC' Ω r φ hBg hExt CH B hBD hBO hBR hBF F hOL hRL hFL ε he ⟨huε.1.le,huε.2⟩
  have heq : MgEndA.radiusError r V₀ ε = ηR := by
    have hne := (abs_pos.mpr huε.2.ne).ne'
    unfold MgEndA.radiusError
    rw [hR]
    field_simp
    ring
  refine ⟨heq ▸ hηR.trans hRadius.le,?_,?_⟩
  · have hLε := (lt_div_iff₀ hL).mp hbε.2
    change |16 * ((2:ℝ)^(ε*(2-ε)) * g^(-ε*(2-ε)))-1| ≤ L*ε at hfactor
    linarith only [(abs_le.mp hfactor).2,hLε]
  · have hCenter :=
      (NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV.1 hBg).2
    obtain ⟨_,η,_,_,hγ,hη⟩ := hG' Ω r φ hBg.1 hCenter CH B hBD hBO hBR hBF
      F hOL hRL hFL (uEps ε) ⟨huε.1.le,huε.2⟩ V₀ ⟨hV.1.le,le_rfl⟩
    exact ⟨η,hγ,hη⟩

/-- Graph node MG-APP#eps1-choice, standing
background form. The B0 exterior rows suffice for the largest threshold
uniformly in all backgrounds with those standing coefficients. -/
theorem mgApp_eps1Choice (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (κ C C_I : ℝ) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ U Vstar CΓ : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CΓ ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar,
    ∃ ε₁ > 0,
    IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
      |uEps ε| < |uIn| ∧ CΓ * |uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      FrontierBP.IsB0Background n Λ κ C C_I uIn V₀ Ω r φ →
      let g := MgEndA.physicalGamma (b0P n uIn V₀) Ω r (uEps ε,V₀)
      |MgEndA.radiusError r V₀ ε| ≤ 1/100 ∧
      16 * ((2:ℝ)^(ε*(2-ε)) * g^(-ε*(2-ε))) ≤ 129/100 ∧
      ∃ η : ℝ, g = (4*(b0c n^2+2)/|Λ|) * |uEps ε|^(-2:ℝ) * (1+η) ∧
        |η| ≤ CΓ * |uEps ε|^(2-b0alpha n)} ε₁ ∧
    (∀ ε ∈ Ioo 0 ε₁, uEps ε ∈ Ioo uIn 0 ∧
      MapsTo (fun V => (uEps ε,V)) (forwardConeInterval n V₀ ε) (b0P n uIn V₀)) := by
  obtain ⟨UG,hUG,CΓ,hCΓ,hG⟩ :=
    BnChainA.bn03_physical_gamma_exterior n hn Λ κ (C+1) hΛ hκ (by linarith)
  let U := min UG 1
  refine ⟨U,1,CΓ,lt_min hUG zero_lt_one,zero_lt_one,hCΓ,?_⟩
  intro uIn hu V₀ hV
  have hUin : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith [hu.1]
  let A := 4*(b0c n^2+2)/|Λ|
  let e := fun ε : ℝ => CΓ * |uEps ε|^(2-b0alpha n)
  have hA : 0 < A := div_pos (by positivity) (abs_pos.mpr hΛ.ne)
  have huZero : Tendsto (fun ε : ℝ => |uEps ε|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero] using (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).abs
  have heZero : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    simpa only [e,Real.zero_rpow (b0Par_two_sub_alpha n hn).2.1.ne',mul_zero] using
      (huZero.rpow_const (Or.inr (b0Par_two_sub_alpha n hn).2.1.le)).const_mul CΓ
  have heNeg : Tendsto (fun ε => -e ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using heZero.neg
  have hrpow : 0 < b0c n^2+1 := by positivity
  have hrZero : Tendsto (fun ε => (2*C) * |uEps ε|^(b0c n^2+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hrpow.ne',mul_zero] using
      (huZero.rpow_const (Or.inr hrpow.le)).const_mul (2*C)
  have hlabels {ε : ℝ} (he : 0 < ε) (ha : |uEps ε| < |uIn|) : uEps ε ∈ Ioo uIn 0 := by
    have hneg := uEps_neg he
    rw [abs_of_neg hneg,abs_of_neg hu.2] at ha
    exact ⟨by linarith only [ha], hneg⟩
  suffices h : ∃ t : ℝ, 0 < t ∧ IsGreatest _ t by
    obtain ⟨t,ht,hmax⟩ := h
    refine ⟨t,ht,hmax,?_⟩
    intro ε hε
    have hlabel := hlabels hε.1 (hmax.1.2 ε hε).1
    exact ⟨hlabel,fun V hV => ⟨hlabel.1.le,hlabel.2,hV.1,hV.2⟩⟩
  apply Mgapp295.mgApp_eps1_largest_of_eventually
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    huZero.eventually (eventually_lt_nhds (abs_pos.mpr hu.2.ne)),
    heZero.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/100)),
    hrZero.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/100)),
    Mgapp295.mgApp_gamma_factor_eventually hA (fun ε => -e ε) heNeg]
    with ε hε hLabel he hRadius hFactor
  refine ⟨hLabel,he.le,?_⟩
  intro Ω r φ hBg g
  have huε := hlabels hε.1 hLabel
  have hExt := hBg.2.2.2.2.2.2.2.2
  have hRadiusRow (p : ℝ × ℝ) (hp : p ∈ regionExt uIn V₀) :
      |r p + p.1/2| ≤ C * |p.1|^(b0c n^2+2) := (hExt p hp).2.2.2.2.2.2.1
  have hRows (p : ℝ × ℝ) (hp : p ∈ regionExt uIn V₀) :
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V₀) r p ∧
      |r p| ≤ (C+1) * |p.1| ∧
      |partialV (regionExt uIn V₀) φ p| ≤ (C+1) * |p.1|^(b0c n^2+1) := by
    refine ⟨(hBg.2.2.1 p hp).1,?_,?_⟩
    · have hpu : |p.1| ≤ 1 := by
        rw [abs_of_neg hp.2.1]
        have hU1 := hUin.trans (min_le_right UG 1)
        rw [abs_of_neg hu.2] at hU1
        linarith [hp.1]
      have hpow := Real.rpow_le_self_of_le_one (abs_nonneg p.1) hpu
        (show (1:ℝ) ≤ b0c n^2+2 by linarith only [sq_nonneg (b0c n)])
      calc
        |r p| ≤ |r p + p.1/2| + |p.1/2| := by
          simpa only [add_sub_cancel_right] using abs_sub (r p + p.1/2) (p.1/2)
        _ ≤ C * |p.1| + |p.1| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact add_le_add ((hRadiusRow p hp).trans (mul_le_mul_of_nonneg_left hpow hC.le)) le_rfl
        _ ≤ (C+1) * |p.1| := by nlinarith only [abs_nonneg p.1]
    · have hs := (hExt p hp).2.2.2.2.1 1 le_rfl (by norm_num)
      simp only [Function.iterate_one, Nat.cast_one, one_mul] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨_,η,_,_,hγ,hη⟩ :=
    hG uIn (hUin.trans (min_le_left UG 1)) hu.2 V₀ hV Ω r φ hBg.1
      (fun p hp => (hBg.2.1 p hp).2.2) hRows (uEps ε) ⟨huε.1.le,huε.2⟩
      V₀ ⟨hV.1.le,le_rfl⟩
  have hη' : |η| ≤ e ε := hη
  have hγ' : g = A * |uEps ε|^(-2:ℝ) * (1+η) := hγ
  have hRadiusAbs := hRadiusRow (uEps ε,V₀) ⟨huε.1.le,huε.2,hV.1.le,le_rfl⟩
  obtain ⟨_,hRadiusRel⟩ := MgEndA.mgAppMass_radiusRelative (c := b0c n) huε.2 hRadiusAbs
  refine ⟨hRadiusRel.trans hRadius.le,?_,η,hγ',hη⟩
  have hBase : 0 < A * |uEps ε|^(-2:ℝ) :=
    mul_pos hA (Real.rpow_pos_of_pos (abs_pos.mpr huε.2.ne) _)
  have hWorst : 0 < A * |uEps ε|^(-2:ℝ) * (1 + -e ε) :=
    mul_pos hBase (by linarith only [he])
  have hWorstLe : A * |uEps ε|^(-2:ℝ) * (1 + -e ε) ≤ g := by
    rw [hγ']
    apply mul_le_mul_of_nonneg_left _ hBase.le
    linarith only [(abs_le.mp hη').1]
  have hExponent : -ε*(2-ε) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hε.1.le) (by linarith [hε.2])
  have hCompare := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hWorst hWorstLe hExponent)
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (ε*(2-ε)))
  have hBound := hCompare.trans hFactor
  linarith only [hBound]

/-- Graph node MG-APP#eps1-choice, literal uniform
scope obstruction for item 1, which is independent of all background fields. -/
theorem mgApp_eps1Choice_uniform_obstruction (U : ℝ) (hU : 0 < U) :
    ¬ ∃ ε₁ > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ ε ∈ Ioo 0 ε₁, |uEps ε| < |uIn| := by
  rintro ⟨e,he,h⟩
  apply FrontierW84.mgAppMass_literal_uniform_endpoint_obstruction U hU
  refine ⟨e,he,fun u hu ε hε => ?_⟩
  have habs := h u hu ε hε
  have hn := uEps_neg hε.1
  rw [abs_of_neg hn,abs_of_neg hu.2] at habs
  exact ⟨by linarith only [habs],hn⟩

end CriticalCollapse.FrontierW86
