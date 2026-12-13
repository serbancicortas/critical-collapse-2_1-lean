module

public import CriticalCollapse.Proofs.FrontierW83.AppData
public import CriticalCollapse.Proofs.FrontierW86.AppMass
public import CriticalCollapse.Proofs.FrontierW86.EpsilonChoice
public import CriticalCollapse.Proofs.Gt21Fix188.Main
public import CriticalCollapse.Proofs.LocPos.DataMass
public import CriticalCollapse.Proofs.SealMG.Main

@[expose] public section

namespace CriticalCollapse.FrontierW75

open Set B0 CextO Elem Eps290 P51x289
open scoped ContDiff
set_option autoImplicit false

/-- Graph node MG-APP (MASS-GAP L.867). The endpoint form of the
sealed finite-cone theorem fills the GT-21 maximal development. -/
private theorem mgApp_fullTriangle {Λ R : ℝ} {d : ℝ → ℝ}
    (hΛ : Λ < 0) (hR : 0 < R) (hReg : ContDiffOn ℝ 3 d (Icc 0 R))
    (hm : dataMass Λ R d R < 1) :
    ∀ (D : Set (ℝ × ℝ)) (Ωd rd φd : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ R d D Ωd rd φd → D = domainOfDependence R := by
  intro D Ωd rd φd hD
  have hUnion := Gt21Fix188.gt21 ⟨D,Ωd,rd,φd,hD.1⟩
  let T := GtChain176.unionDomain 2 Λ R d
  let f := GtChain176.unionFields 2 Λ R d
  have hMax := hUnion.2.1.1 (fun p => (f p).1) (fun p => (f p).2.1)
    (fun p => (f p).2.2) (fun _ hp => Gt21Fix188.unionFields_eq_unionFields' hp)
  have hDEq : D = T := (hUnion.2.1.2 D Ωd rd φd hD).1
  have hEnd : 2 * R ∈ Ioc 0 (2 * R) := ⟨by positivity,le_rfl⟩
  have hMassEq := (LocPos.mgDataMass hΛ hReg hMax.1
    (show 2 * R ∈ Icc 0 (2 * R) from ⟨hEnd.1.le,hEnd.2⟩)).2.2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hMassEq
  have hFinite := SealMG.massGap_finiteCone_proof Λ hΛ R d hReg T _ _ _ hMax (2*R)
    hEnd (hMassEq.trans_lt hm)
  exact hDEq.trans (Subset.antisymm hMax.1.2.1 (fun _ hp => hFinite ⟨hp,hp.2.2⟩))

/-- Graph node MG-APP (MASS-GAP L.84–89, L.858–868). For the fixed
admissible labels of the Prop. 5.1 background, the Definition 6.1
area-radius datum is classical C³ and has the strict endpoint mass gap.
Every maximal classical C² development has the whole finite triangle
as its domain. -/
theorem mgApp (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn ∈ Ioo (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar, ∃ ε₁ > 0,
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
    ∀ ε ∈ Ioo 0 ε₁,
      let R := r (uEps ε, V₀)
      let d := forwardDatum n r φ V₀ ε
      ContDiffOn ℝ 3 d (Icc 0 R) ∧
      dataMass Λ R d R ≤ 1 - (7/4)/dataGamma R d R ∧
      1 - (7/4)/dataGamma R d R < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ωd rd φd : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D Ωd rd φd → D = domainOfDependence R := by
  obtain ⟨UE, VE, _, hUE, hVE, _, hChoice⟩ :=
    FrontierW86.mgApp_eps1Choice_sourceLimit n hn Λ hΛ
  obtain ⟨UM, VM, hUM, hVM, hMass⟩ := FrontierW86.mgAppMass_sourceLimit n hn Λ hΛ
  obtain ⟨UD, VD, hUD, hVD, hData⟩ := FrontierW83.mgAppData n hn Λ hΛ
  let U := min UD (min UE (min UM 1))
  let V := min VD (min VE VM)
  refine ⟨U,V,lt_min hUD (lt_min hUE (lt_min hUM zero_lt_one)),
    lt_min hVD (lt_min hVE hVM),?_⟩
  intro uIn hu V₀ hV₀
  have huD : uIn ∈ Ioo (-UD) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have hUrest := min_le_right UD (min UE (min UM 1))
  have hUE' : U ≤ UE := hUrest.trans (min_le_left _ _)
  have hUM' : U ≤ UM := hUrest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huSmall : -1 < uIn :=
    (neg_le_neg (hUrest.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_lt hu.1
  have hVrest := min_le_right VD (min VE VM)
  obtain ⟨eE, heE, _, hlabels⟩ := hChoice uIn
    ⟨(neg_le_neg hUE').trans hu.1.le,hu.2⟩ V₀
    ⟨hV₀.1,hV₀.2.trans (hVrest.trans (min_le_left _ _))⟩
  obtain ⟨eM, heM, hM⟩ := hMass uIn
    ⟨(neg_le_neg hUM').trans hu.1.le,hu.2⟩ V₀
    ⟨hV₀.1,hV₀.2.trans (hVrest.trans (min_le_right _ _))⟩
  refine ⟨min eE eM, lt_min heE heM, ?_⟩
  intro Ω r φ hBg κ hExt CH B hDomain hΩ hr hφ F hOL hRL hFL ε hε R d
  have hεE : ε ∈ Ioo 0 eE := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hεM : ε ∈ Ioo 0 eM := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  have huε := (hlabels ε hεE).1
  have heps1 := (bn01_between_iff hu.2 huSmall hε.1).mp huε
  have hDatum := hData uIn huD V₀ ⟨hV₀.1,hV₀.2.trans (min_le_left _ _)⟩
    Ω r φ hBg hExt eE heE ε ⟨hε.1,lt_min hεE.2 heps1⟩
  have hReg : ContDiffOn ℝ 3 d (Icc 0 R) := hDatum.2.2.1
  have hR : 0 < R :=
    (MgEndA.mgAppData_radiusV_of_inputs hn hΛ hu.2 hV₀.1 hBg hExt hε.1
      ⟨huε.1.le,huε.2⟩).2.2.2.2.1
  obtain ⟨_, hBound, hStrict, _, _⟩ := (hM Ω r φ hBg hExt CH B hDomain hΩ hr hφ
    F hOL hRL hFL).1 ε hεM
  refine ⟨hReg,hBound,hStrict,?_⟩
  exact mgApp_fullTriangle hΛ hR hReg (hBound.trans_lt hStrict)

/-- Graph node MG-APP (MASS-GAP L.84–89, L.858–868), for each
standing B0 background with fixed quantitative coefficients. Both
cone labels are fixed before the epsilon cutoff, and the cutoff is
uniform in the fields satisfying those standing data. -/
theorem mgApp_standing
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (C C_I : ℝ) (hC : 0 < C) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn ∈ Ioo (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar, ∃ ε₁ > 0,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      FrontierBP.IsB0Background n Λ κ C C_I uIn V₀ Ω r φ →
    ∀ ε ∈ Ioo 0 ε₁,
      let R := r (uEps ε,V₀)
      let d := forwardDatum n r φ V₀ ε
      ContDiffOn ℝ 3 d (Icc 0 R) ∧
      dataMass Λ R d R ≤ 1 - (7/4)/dataGamma R d R ∧
      1 - (7/4)/dataGamma R d R < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ωd rd φd : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D Ωd rd φd → D = domainOfDependence R := by
  intro κ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UE,VE,_,hUE,hVE,_,hChoice⟩ :=
    FrontierW86.mgApp_eps1Choice n hn Λ hΛ κ C C_I hκ hC
  obtain ⟨UM,VM,hUM,hVM,hMass⟩ := FrontierW86.mgAppMass n hn Λ hΛ κ C C_I hκ hC
  obtain ⟨UD,VD,hUD,hVD,hData⟩ := FrontierW83.mgAppData n hn Λ hΛ
  let U := min UD (min UE (min UM 1))
  let V := min VD (min VE VM)
  refine ⟨U,V,lt_min hUD (lt_min hUE (lt_min hUM zero_lt_one)),
    lt_min hVD (lt_min hVE hVM),?_⟩
  intro uIn hu V₀ hV₀
  have huD : uIn ∈ Ioo (-UD) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have hUrest := min_le_right UD (min UE (min UM 1))
  have hUE' : U ≤ UE := hUrest.trans (min_le_left _ _)
  have hUM' : U ≤ UM := hUrest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huSmall : -1 < uIn :=
    (neg_le_neg (hUrest.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_lt hu.1
  have hVrest := min_le_right VD (min VE VM)
  obtain ⟨eE,heE,_,hLabels⟩ := hChoice uIn
    ⟨(neg_le_neg hUE').trans hu.1.le,hu.2⟩ V₀
    ⟨hV₀.1,hV₀.2.trans (hVrest.trans (min_le_left _ _))⟩
  obtain ⟨eM,heM,hM⟩ := hMass uIn
    ⟨(neg_le_neg hUM').trans hu.1.le,hu.2⟩ V₀
    ⟨hV₀.1,hV₀.2.trans (hVrest.trans (min_le_right _ _))⟩
  refine ⟨min eE eM,lt_min heE heM,?_⟩
  intro Ω r φ hBg ε hε R d
  have he : ε ∈ Ioo 0 eE := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hm : ε ∈ Ioo 0 eM := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  have huε := (hLabels ε he).1
  have heps1 := (bn01_between_iff hu.2 huSmall he.1).mp huε
  have hDatum := hData uIn huD V₀ ⟨hV₀.1,hV₀.2.trans (min_le_left _ _)⟩
    Ω r φ hBg.1 hBg.2.2.1 eE heE ε ⟨he.1,lt_min he.2 heps1⟩
  have hReg : ContDiffOn ℝ 3 d (Icc 0 R) := hDatum.2.2.1
  have hR : 0 < R := (MgEndA.mgAppData_radiusV_of_inputs hn hΛ hu.2 hV₀.1
    hBg.1 hBg.2.2.1 he.1 ⟨huε.1.le,huε.2⟩).2.2.2.2.1
  obtain ⟨_,hBound,hStrict,_,_⟩ := (hM Ω r φ hBg).1 ε hm
  exact ⟨hReg,hBound,hStrict,mgApp_fullTriangle hΛ hR hReg (hBound.trans_lt hStrict)⟩

/-- Graph node MG-APP (MASS-GAP L.860–865). A cutoff chosen before an
interval of admissible initial labels cannot place each perturbed cone
strictly after its prescribed initial label. -/
theorem mgApp_uniformInitialLabel_obstruction (U : ℝ) (hU : 0 < U) :
    ¬ ∃ ε₁ > 0, ∀ uIn ∈ Ioo (-U) 0, ∀ ε ∈ Ioo 0 ε₁, uEps ε ∈ Ioo uIn 0 := by
  rintro ⟨ε₁,hε₁,h⟩
  exact FrontierW83.mgAppData_uniformConeCap_impossible U hU
    ⟨ε₁,hε₁,fun u hu ε hε => (h u hu ε hε).1.le⟩

end CriticalCollapse.FrontierW75
