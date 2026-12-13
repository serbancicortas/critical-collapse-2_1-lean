module

public import CriticalCollapse.Proofs.FrontierW84.MassConstant
public import CriticalCollapse.Proofs.FrontierW86.EpsilonChoice
public import CriticalCollapse.Proofs.MgEndA.RadiusBase
public import CriticalCollapse.Proofs.FrontierW83.GammaAsymptotics
public import CriticalCollapse.Proofs.Elem.DataMass
public import CriticalCollapse.Proofs.Mgapp295.Mass

@[expose] public section
namespace CriticalCollapse.FrontierW86

open Set Filter Topology B0 B0x287 CextO DoubleNull Elem P51x289
open scoped ContDiff

/-- Graph node MG-APP-MASS, endpoint assembly.
The exact scaling and the three prefix conditions give the quarter bound,
the data-mass margin, and its limiting coefficient. -/
private theorem endpointMass {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ uIn V₀ ε₁ CG : ℝ} (huIn : uIn < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} (hBg : FrontierBP.IsB0Solution n Λ uIn V₀ Ω r φ)
    (hExt : ∀ p ∈ regionExt uIn V₀,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V₀) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    (he₁ : 0 < ε₁) (hlabel : ∀ ε ∈ Ioo 0 ε₁, uEps ε ∈ Ioo uIn 0)
    (hscale : ∀ ε ∈ Ioo 0 ε₁, uEps ε ∈ Ico uIn 0 →
      let R := forwardRadius r V₀ ε
      let g := MgEndA.physicalGamma (b0P n uIn V₀) Ω r (uEps ε,V₀)
      dataGamma R (forwardDatum n r φ V₀ ε) R = (2:ℝ)^(ε*(2-ε)) * g^((1-ε)^2))
    (hbounds : ∀ ε ∈ Ioo 0 ε₁, CG * |uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
      let g := MgEndA.physicalGamma (b0P n uIn V₀) Ω r (uEps ε,V₀)
      |MgEndA.radiusError r V₀ ε| ≤ 1/100 ∧
      16 * ((2:ℝ)^(ε*(2-ε)) * g^(-ε*(2-ε))) ≤ 129/100 ∧
      ∃ η : ℝ, g = (4*(b0c n^2+2)/|Λ|) * |uEps ε|^(-2:ℝ) * (1+η) ∧
        |η| ≤ CG * |uEps ε|^(2-b0alpha n)) :
    let R := forwardRadius r V₀
    let d := forwardDatum n r φ V₀
    let G := fun ε => dataGamma (R ε) (d ε) (R ε)
    let m := fun ε => dataMass Λ (R ε) (d ε) (R ε)
    (∀ ε ∈ Ioo 0 ε₁,
      |Λ| * (R ε)^2 * G ε ≤ 1/4 ∧
      m ε ≤ 1 - (7/4)/G ε ∧ 1 - (7/4)/G ε < 1 ∧ m ε < 1 ∧
      (7/4)/G ε ≤ 1 - m ε ∧ 0 < (7/4)/G ε ∧
      0 < 7 * |Λ| * |uEps ε|^2 / (b0c n^2+2)) ∧
    Tendsto (fun ε => ((7/4)/G ε) / |uEps ε|^2)
      (𝓝[>] 0) (𝓝 (7*|Λ|/(b0c n^2+2))) := by
  intro R d G m
  let A := 4*(b0c n^2+2)/|Λ|
  let g := fun ε => MgEndA.physicalGamma (b0P n uIn V₀) Ω r (uEps ε,V₀)
  have hA : 0 < A := div_pos (by positivity) (abs_pos.mpr hΛ.ne)
  constructor
  · intro ε he
    have huε := hlabel ε he
    have huε' : uEps ε ∈ Ico uIn 0 := ⟨huε.1.le,huε.2⟩
    obtain ⟨hCε,hηR,hfactor,η,hγ,hη⟩ := hbounds ε he
    let er := MgEndA.radiusError r V₀ ε
    let f := (2:ℝ)^(ε*(2-ε)) * (g ε)^(-ε*(2-ε))
    have huPos := abs_pos.mpr huε.2.ne
    have hRad : R ε = |uEps ε|/2 * (1+er) := by
      dsimp only [R,er,MgEndA.radiusError]
      field_simp [huPos.ne']
      ring
    have hη' := hη.trans hCε
    have hg : 0 < g ε := by
      rw [show g ε = A * |uEps ε|^(-2:ℝ) * (1+η) from hγ]
      exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos huPos _))
        (by linarith only [(abs_le.mp hη').1])
    have hproduct := (Mgapp295.mgAppMass_background_product hΛ (b0Par_c_sq_mem n hn).1.2
      huPos hRad hγ hηR hη').2
    have hfactor' : f ≤ 129/1600 := by
      change 16 * f ≤ 129/100 at hfactor
      linarith only [hfactor]
    have hsmall : |Λ| * (R ε)^2 * G ε ≤ 1/4 := calc
      _ = (|Λ| * (R ε)^2 * g ε) * f := by
        change |Λ| * (R ε)^2 * dataGamma (R ε) (d ε) (R ε) = _
        rw [hscale ε he huε',show (1-ε)^2 = 1 + (-ε*(2-ε)) by ring,
          Real.rpow_add hg, Real.rpow_one]
        dsimp only [f]
        ring
      _ ≤ (31/10)*(129/1600) :=
        mul_le_mul hproduct hfactor' (by dsimp only [f]; positivity) (by norm_num)
      _ ≤ 1/4 := by norm_num
    obtain ⟨_,_,_,_,hRadius,_,_,_,hDatum⟩ :=
      MgEndA.mgAppData_radiusV_of_inputs hn hΛ huIn hV₀ hBg hExt he.1 huε'
    obtain ⟨hMargin, hPos, hMass, hGap⟩ :=
      Mgapp295.mgApp_mass_margin_of_gamma_bound hΛ hRadius.le
        (hDatum.of_le (by norm_num)) hsmall
    have hLeading : 0 < 7 * |Λ| * |uEps ε|^2 / (b0c n^2+2) :=
      div_pos (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hΛ.ne)) (pow_pos huPos 2))
        (by positivity)
    exact ⟨hsmall,hMargin,sub_lt_self _ hPos,hMass,hGap,hPos,hLeading⟩
  · let η := fun ε => g ε / (A * |uEps ε|^(-2:ℝ)) - 1
    have hasym : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        g ε = A * |uEps ε|^(-2:ℝ) * (1+η ε) ∧
        |η ε| ≤ CG * |uEps ε|^(2-b0alpha n) ∧
        G ε = (2:ℝ)^(ε*(2-ε)) * (g ε)^((1-ε)^2) := by
      filter_upwards [Ioo_mem_nhdsGT he₁] with ε he
      have hεu := hlabel ε he
      have hεu' : uEps ε ∈ Ico uIn 0 := ⟨hεu.1.le,hεu.2⟩
      obtain ⟨_,_,_,η₁,hg,hη⟩ := hbounds ε he
      have hηeq : η ε = η₁ := by
        have hne : A * |uEps ε|^(-2:ℝ) ≠ 0 :=
          (mul_pos hA (Real.rpow_pos_of_pos (abs_pos.mpr hεu.2.ne) _)).ne'
        change g ε / (A * |uEps ε|^(-2:ℝ)) - 1 = η₁
        rw [show g ε = A * |uEps ε|^(-2:ℝ) * (1+η₁) from hg]
        rw [mul_div_cancel_left₀ _ hne]
        ring
      rw [hηeq]
      exact ⟨hg,hη,hscale ε he hεu'⟩
    have hlim := Mgapp295.mgAppMass_margin_asymptotic_of_inputs hA
      (b0Par_two_sub_alpha n hn).2.1 g η G hasym
    convert hlim using 2
    dsimp only [A]
    have habs := abs_pos.mpr hΛ.ne
    have hc : 0 < b0c n^2+2 := by positivity
    field_simp
    ring

/-- Graph node MG-APP-MASS.
For every standing B0 background, the epsilon interval from the three
source conditions gives the endpoint mass margin and its asymptotic
coefficient. The background coefficients precede all cutoffs and fields. -/
theorem mgAppMass (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (κ C C_I : ℝ) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar, ∃ ε₁ > 0,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      FrontierBP.IsB0Background n Λ κ C C_I uIn V₀ Ω r φ →
    let R := forwardRadius r V₀
    let d := forwardDatum n r φ V₀
    let G := fun ε => dataGamma (R ε) (d ε) (R ε)
    let m := fun ε => dataMass Λ (R ε) (d ε) (R ε)
    (∀ ε ∈ Ioo 0 ε₁,
      |Λ| * (R ε)^2 * G ε ≤ 1/4 ∧
      m ε ≤ 1 - (7/4)/G ε ∧ 1 - (7/4)/G ε < 1 ∧ m ε < 1 ∧
      (7/4)/G ε ≤ 1 - m ε ∧ 0 < (7/4)/G ε ∧
      0 < 7 * |Λ| * |uEps ε|^2 / (b0c n^2+2)) ∧
    Tendsto (fun ε => ((7/4)/G ε) / |uEps ε|^2)
      (𝓝[>] 0) (𝓝 (7*|Λ|/(b0c n^2+2))) := by
  obtain ⟨U,Vstar,CΓ,hU,hVstar,_,hChoice⟩ :=
    mgApp_eps1Choice n hn Λ hΛ κ C C_I hκ hC
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn hu V₀ hV
  obtain ⟨ε₁,he₁,hgreat,hlabel⟩ := hChoice uIn hu V₀ hV
  refine ⟨ε₁,he₁,?_⟩
  intro Ω r φ hBg
  refine endpointMass hn hΛ (CG := CΓ) hu.2 hV.1 hBg.1 hBg.2.2.1 he₁ (fun ε he => (hlabel ε he).1) ?_ ?_
  · intro ε he hεu R g
    have hV₀ : V₀ ∈ forwardConeInterval n V₀ ε :=
      ⟨(Mga268.mgApp_cone_endpoints he.1 hV.1).le,le_rfl⟩
    change dataGamma (forwardRadius r V₀ ε) (forwardDatum n r φ V₀ ε) (r (uEps ε,V₀)) = _
    rw [MgEndA.mgAppMass_gammaModel,
      MgEndA.mgAppMass_backgroundGamma_of_inputs hn hΛ hu.2 hV.1 hBg.1 hBg.2.2.1 he.1 hεu V₀ hV₀]
    rfl
  · intro ε he
    obtain ⟨_,hCε,hest⟩ := hgreat.1.2 ε he
    exact ⟨hCε,hest Ω r φ hBg⟩

/-- Graph node MG-APP-MASS.
The actual Definition 6.1 datum has the quarter bound and the positive
endpoint mass margin, whose asymptotic coefficient is explicit.
The interval is the greatest admissible prefix for the fixed labels. -/
theorem mgAppMass_sourceLimit (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar, ∃ ε₁ > 0,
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
    let R := forwardRadius r V₀
    let d := forwardDatum n r φ V₀
    let G := fun ε => dataGamma (R ε) (d ε) (R ε)
    let m := fun ε => dataMass Λ (R ε) (d ε) (R ε)
    (∀ ε ∈ Ioo 0 ε₁,
      |Λ| * (R ε)^2 * G ε ≤ 1/4 ∧
      m ε ≤ 1 - (7/4)/G ε ∧ 1 - (7/4)/G ε < 1 ∧ m ε < 1 ∧
      (7/4)/G ε ≤ 1 - m ε ∧ 0 < (7/4)/G ε ∧
      0 < 7 * |Λ| * |uEps ε|^2 / (b0c n^2+2)) ∧
    Tendsto (fun ε => ((7/4)/G ε) / |uEps ε|^2)
      (𝓝[>] 0) (𝓝 (7*|Λ|/(b0c n^2+2))) := by
  obtain ⟨UE,VE,CΓ,hUE,hVE,_,hE⟩ := mgApp_eps1Choice_sourceLimit n hn Λ hΛ
  obtain ⟨UG, VG, _, hUG, hVG, _, _, _, hG⟩ :=
    FrontierW83.mgAppMass_gammaAsymptotics n hn Λ hΛ
  refine ⟨min UE UG,min VE VG,lt_min hUE hUG,lt_min hVE hVG,?_⟩
  intro uIn hu V₀ hV₀
  obtain ⟨ε₁,he₁,hgreat,hlabel⟩ := hE uIn
    ⟨(neg_le_neg (min_le_left UE UG)).trans hu.1,hu.2⟩
    V₀ ⟨hV₀.1,hV₀.2.trans (min_le_left VE VG)⟩
  refine ⟨ε₁,he₁,?_⟩
  intro Ω r φ hBg κ hExt CH B hBD hBO hBR hBF F hOL hRL hFL
  have hCenter :=
    (NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV₀.1 hBg).2
  have hG' := hG uIn ⟨(neg_le_neg (min_le_right UE UG)).trans hu.1,hu.2⟩
    V₀ ⟨hV₀.1,hV₀.2.trans (min_le_right VE VG)⟩ Ω r φ hBg hCenter hExt CH B hBD hBO hBR hBF
    F hOL hRL hFL
  refine endpointMass hn hΛ (CG := CΓ) hu.2 hV₀.1 hBg hExt he₁ (fun ε he => (hlabel ε he).1) ?_ ?_
  · intro ε he hεu
    exact hG'.1 ε he.1 hεu V₀ ⟨(Mga268.mgApp_cone_endpoints he.1 hV₀.1).le,le_rfl⟩
  · intro ε he
    obtain ⟨_,hCε,hest⟩ := hgreat.1.2 ε he
    exact ⟨hCε,hest Ω r φ hBg hExt CH B hBD hBO hBR hBF F hOL hRL hFL⟩

/-- Graph node MG-APP-MASS, literal range obstruction.
No uniform positive cutoff places every endpoint on its prescribed cone. -/
theorem mgAppMass_uniformConeRange_obstruction (U : ℝ) (hU : 0 < U) :
    ¬ ∃ ε₁ > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ ε ∈ Ioo 0 ε₁, uEps ε ∈ Ico uIn 0 :=
  FrontierW84.mgAppMass_literal_uniform_endpoint_obstruction U hU

end CriticalCollapse.FrontierW86
