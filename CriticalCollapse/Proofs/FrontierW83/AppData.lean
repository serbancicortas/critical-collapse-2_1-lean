module

public import CriticalCollapse.Proofs.FrontierMG.Radius
public import CriticalCollapse.Proofs.FrontierW80.GaugeLapse
public import CriticalCollapse.Proofs.FrontierNC.CharacteristicData
public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete
public import CriticalCollapse.Proofs.Mgapp295.Data

@[expose] public section
namespace CriticalCollapse.FrontierW83

open Set B0 B0x287 CextO DoubleNull Elem Eps290 EpsChainA GammaCe MgEndA
open scoped ContDiff

/-- Graph node MG-APP-DATA. A cap independent of the
initial label cannot ensure that every source cone is in the B0 domain
when the allowed initial labels range up to zero. -/
theorem mgAppData_uniformConeCap_impossible (U : ℝ) (hU : 0 < U) :
    ¬ ∃ ε₁ > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₁,
      uIn ≤ uEps ε := by
  rintro ⟨ε₁,hε₁,hcap⟩
  let ε := ε₁ / 2
  have he : ε ∈ Ioo 0 ε₁ := ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  let uIn := max (-U / 2) (uEps ε / 2)
  have hu : uIn ∈ Ioo (-U) 0 :=
    ⟨(show -U < -U / 2 by linarith).trans_le (le_max_left _ _),
      max_lt (by linarith) (by linarith [uEps_neg he.1])⟩
  have hf := hcap uIn hu ε he
  linarith [le_max_right (-U / 2) (uEps ε / 2), uEps_neg he.1]

/-- Graph node MG-APP-DATA. On each admissible
Def. 6.1 cone of a supplied B0 background, the area datum is classically
C³, the two positive lapse prescriptions give the unique model traces,
and the exterior lapse is C³. The Hawking mass agrees in null gauges. -/
theorem mgAppData
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V₀ ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (B0x287.paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1/2) →
    (∀ p ∈ regionExt uIn V₀,
      kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤
        partialV (regionExt uIn V₀) r p ∧
      0 < kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) →
    ∀ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) (min ε₁ (eps1 uIn)),
      let a := uEps ε
      let vC := b0vC n Λ a
      let VC := b0VC n Λ a
      let I := Ico a 0
      let J := Icc VC V₀
      let Rp := fun v => r (a,b0Vchart n v)
      let Pp := fun v => φ (a,b0Vchart n v)
      let Re := fun V => r (a,V)
      let Pe := fun V => φ (a,V)
      let R := forwardRadius r V₀ ε
      let d := forwardDatum n r φ V₀ ε
      let L := dataOmega2 R d
      0 ∈ Icc 0 R ∧ r (a,0) ∈ Icc 0 R ∧ ContDiffOn ℝ 3 d (Icc 0 R) ∧
      (∀ ρ ∈ Icc 0 R, d ρ = (1-ε)*φ (a,forwardAreaInverse n r V₀ ε ρ)) ∧
      (∀ V ∈ forwardConeInterval n V₀ ε,
        let vModel := 2 * Re V
        vModel ∈ Icc 0 (2*R) ∧ Re V = vModel/2 ∧ (1-ε)*Pe V = d (vModel/2)) ∧
      (∃! trace : Icc 0 (2*R) → ℝ × ℝ × ℝ,
        ∀ v, trace v = ((v : ℝ)/2,d ((v : ℝ)/2),L ((v : ℝ)/2))) ∧
      (∃ O OB : ℝ → ℝ,
        (∀ v ∈ I, 0 < O v) ∧ (∀ V ∈ J, 0 < OB V) ∧
        (OB VC)^2 = 2*(n:ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*(O vC)^2 ∧
        (∀ v ∈ I, HasDerivWithinAt (fun s => Real.log ((O s)^2))
          (interiorLapseCoefficient a ε Rp Pp v) I v) ∧
        (∀ V ∈ J, HasDerivWithinAt (fun s => Real.log ((OB s)^2))
          (exteriorLapseCoefficient VC V₀ ε Re Pe V) J V) ∧
        (∀ v ∈ I, (O v)^2 = derivWithin (fun w => 2 * Rp w) I v * L (Rp v)) ∧
        (∀ V ∈ J, (OB V)^2 = derivWithin (fun W => 2 * Re W) J V * L (Re V)) ∧
        O a = 1 ∧ L 0 = 1 ∧ ContDiffOn ℝ 3 OB J) ∧
      (∀ (k : ℕ) (D : Set (ℝ × ℝ)) (Ωd rd φd : ℝ × ℝ → ℝ),
        IsDevelopment k Λ R d D Ωd rd φd →
        ∀ v ∈ Icc 0 (2*R), rd (0,v) = v/2 ∧ φd (0,v) = d (v/2) ∧
          Ωd (0,v) = L (v/2) ∧ hawkingMass Λ D Ωd rd (0,v) = dataMass Λ R d (v/2)) ∧
      (∀ (k : ℕ) (f fi g gi : ℝ → ℝ) (A A' B B' : Set ℝ) (Db D : Set (ℝ × ℝ))
        (Ωb rb φb Ωd rd φd : ℝ × ℝ → ℝ),
        IsNullReparam (k+1) f fi g gi A A' B B' Db D →
        (∀ q ∈ Db, rd (f q.1,g q.2) = rb q) →
        (∀ q ∈ Db, φd (f q.1,g q.2) = φb q) →
        (∀ q ∈ Db, Ωd (f q.1,g q.2) =
          Ωb q / (derivWithin f A q.1 * derivWithin g B q.2)) →
        IsDoubleNullSolution k Λ Db Ωb rb φb →
        ∀ q ∈ Db, hawkingMass Λ D Ωd rd (f q.1,g q.2) = hawkingMass Λ Db Ωb rb q) := by
  let K := b0K n Λ ^ (-(1/(b0c n^2+1)))
  have hK : 0 < K := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  obtain ⟨U₀,hU₀,Vstar,hVstar,_⟩ :=
    FrontierNC.nonCollapsingDataOnUEpsilonDefinition n hn Λ hΛ
  refine ⟨min U₀ (min 1 K),Vstar,lt_min hU₀ (lt_min zero_lt_one hK),hVstar,?_⟩
  intro uIn hu V₀ hV₀ Ω r φ hBG hExt ε₁ _ ε hε a vC VC I J Rp Pp Re Pe R d L
  have huSmall : -(min 1 K) < uIn := (neg_le_neg (min_le_right _ _)).trans_lt hu.1
  have hu1 : -1 < uIn := (neg_le_neg (min_le_left (1 : ℝ) K)).trans_lt huSmall
  have hgap : |uIn| < K := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp huSmall).trans_le (min_le_right _ _)
  have hεu := (bn01_between_iff hu.2 hu1 hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))
  have ha : a ∈ Ico uIn 0 := ⟨hεu.1.le,hεu.2⟩
  have havC : a < vC := (b0Par_P1 n hn hΛ hu.2).mpr hgap a ha
  have hvC : vC < 0 := b0vC_neg n hΛ ha.2
  have hVC : VC < 0 := b0Vchart_neg hvC
  have hn₁ : 1 ≤ n := by omega
  have hchart : inverseOutgoingChart n VC = vC := sourceChart_inverse hn₁ hvC
  have hstart : a < inverseOutgoingChart n VC := by rwa [hchart]
  obtain ⟨hRp,hPp,hRe,hPe,hRv,hRV,_,_,_⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ hu.2 hV₀.1 hBG hExt ha hVC hstart
  obtain ⟨O,_,hO,hOa,hRayp,_⟩ :=
    EpsChainA.nonCollapsingDataOnUEpsilonDefinition_lapseOdeInterior ha.2 ε hRp hPp hRv
  have hCv : inverseOutgoingChart n VC ∈ I := ⟨hstart.le, by rwa [hchart]⟩
  obtain ⟨OB,_,hOB,hMatch,hRaye,_⟩ :=
    EpsChainA.nonCollapsingDataOnUEpsilonDefinition_lapseOdeExterior hn₁ hVC hV₀.1
      (hO _ hCv) ε hRe hPe hRV
  rw [hchart] at hMatch
  obtain ⟨hg,_,_,_,hLp,hLe,_,_,_,_,_,hL0,hdev,_,hOBreg⟩ :=
    FrontierW80.mgAppData_gaugeLapse hn hΛ hu.2 hV₀.1 hgap hBG hExt hε.1 ha
      O OB hO hOB hOa hMatch hRayp hRaye
  have hpos := mgApp_radiusPositive_of_inputs hn hΛ hu.2 hV₀.1 hBG hExt
  have hnt : ¬ HasTrappedCircle (b0P n uIn V₀) r := by
    rintro ⟨p,hp,ht⟩
    exact (hpos p hp).not_gt ht
  obtain ⟨_,hIm,hr0,_,_,_,_,_,_,_,_,hd⟩ :=
    FrontierMG.mgAppData_radiusMapData n hn Λ hΛ uIn V₀ hu.2 hV₀.1 hgap Ω r φ hBG.1
      (contDiffOn_infty.mpr fun k => (hBG.2.1 k).2.1)
      (fun u ht => ⟨(hBG.2.2 u ht).1,(hBG.2.2 u ht).2.2.2⟩) hnt ε hε.1 ha
  have harea (V : ℝ) (hV : V ∈ forwardConeInterval n V₀ ε) : r (a,V) ∈ Icc 0 R := by
    rw [← hIm]
    exact ⟨V,hV,rfl⟩
  have hzero : (0 : ℝ) ∈ Icc 0 R := by
    change r (a,b0VGamma n a) = 0 at hr0
    have h := harea (b0VGamma n a)
      ⟨le_rfl,(b0Vchart_neg (n := n) ha.2).le.trans hV₀.1.le⟩
    simpa only [hr0] using h
  have hseam : r (a,0) ∈ Icc 0 R :=
    harea 0 ⟨(b0Vchart_neg (n := n) ha.2).le,hV₀.1.le⟩
  refine ⟨hzero,hseam,hd,fun _ _ => rfl,hg,Mgapp295.mgAppData_uniqueModelTrace R d,?_,?_,?_⟩
  · exact ⟨O,OB,hO,hOB,hMatch,hRayp,hRaye,fun v hv => (hLp v hv).1,
      fun V hV => (hLe V hV).1,hOa,hL0,hOBreg⟩
  · intro k D Ωd rd φd hD v hv
    obtain ⟨hr,hφ,hΩ,_,hm⟩ := (hdev k D Ωd rd φd hD).2 v hv
    exact ⟨hr,hφ,hΩ,hm⟩
  · intro k f fi g gi A A' B B' Db D Ωb rb φb Ωd rd φd hmap hr hφ hΩ hs q hq
    exact (hawkingMass_sign_reparam hmap hr hφ hΩ hs hq).1

end CriticalCollapse.FrontierW83
