module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.ExteriorBackground
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FullBackground
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.NearCentreFamily
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionalCoverage
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.TerminalData
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.IncomingProfiles
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.UpperStripRows
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.ExteriorRows
public import CriticalCollapse.Proofs.RrChainC.StripSourceWidth
public import CriticalCollapse.Proofs.RrChainD.TerminalTraceConvergence
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter B0 B0x287 BnChainA DoubleNull Elem Gcc258 Geom LocRi191 NCData P66ExtA Rrx294

set_option autoImplicit false

/-- Apply the exterior interface to the same maximal development returned
by strip two. Its terminal traces satisfy that interface on the whole cone.
Exterior coverage then forces the full mixed domain. -/
theorem mainNoncollapsing_regionalFullWidth
    (hExterior : Skel.P_exterior_region_epsilon_proposition)
    (hStrip : Skel.P_region_ii_epsilon_part_2_proposition)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀, ∀ Cbg > (0 : ℝ),
    ∃ U > 0, ∃ VStar > 0, ∃ CStrip ≥ (1 : ℝ), ∃ CExt > 0,
    ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 VStar,
    ∀ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
    IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV →
    let c := b0c n
    let kappa := kappaLN n c Λ
    let CE := max Cbg 1
    let VSharp := min (min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(c ^ 2 + 2)) * V₀ / 2) V₀
    let Ωb : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then
      2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) * Ω (p.1, -|p.2| ^ (2 * (n : ℝ))) else ΩV p
    let rb : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then r (p.1, -|p.2| ^ (2 * (n : ℝ))) else rV p
    let φb : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then φ (p.1, -|p.2| ^ (2 * (n : ℝ))) else φV p
    ∃ ε₀ > 0, ∃ CIn > 0, ∀ ε ∈ Ioo 0 ε₀,
    let t := uEps ε
    let v := epsilonSeam c Λ ε
    let Vε := epsilonVSeam n c Λ ε
    let T := bnTildeV n a V₀ Ωb rb ε
    let datum := phiCenterLog (cEps c ε)
    ∃ K J : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    ∃ d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀)) centerLine datum
      (fun p => Real.exp (mixedDatum t datum XL p).2.1)
      (fun p => (mixedDatum t datum XL p).1) (fun p => (mixedDatum t datum XL p).2.2),
    IsMaximalBackwardDevelopment d ∧ d.domain = kM a t (K V₀) ∧
    a < t ∧ t < v ∧ Vε < 0 ∧ K Vε = v ∧
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
      (Icc (b0VGamma n t) V₀) (Icc t (K V₀)) ∧
    (∀ V ∈ Icc (b0VGamma n t) V₀,
      let s := partialV (b0P n a V₀) rb (t, V)
      let γ := Gt36.bondiGamma (b0P n a V₀) Ωb rb (t, V)
      d.radius (t, K V) = rb (t, V) ∧ d.scalar (t, K V) = (1 - ε) * φb (t, V) ∧
      d.lapse (t, K V) * J V = (2 : ℝ) ^ (ε * (2 - ε)) * γ ^ ((1 - ε) ^ 2) * s) ∧
    (∀ p ∈ d.domain, 0 < partialV d.domain d.radius p) ∧
    IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc 0 V₀)) (Icc 0 V₀) (Icc 0 (T V₀)) ∧
    0 < VSharp ∧ VSharp < V₀ ∧ 2 * VSharp ≤ T V₀ ∧
    (let S := strip2 a t Vε
     let map := fun p : ℝ × ℝ => (p.1, K p.2)
     let Ω₂ := fun p : ℝ × ℝ => d.lapse (map p) * derivWithin K (Icc Vε 0) p.2
     IsDoubleNullSolution 3 Λ S Ω₂ (d.radius ∘ map) (d.scalar ∘ map)) ∧
    let W := T V₀
    let H := K ∘ Function.invFunOn T (Icc 0 V₀)
    let ΩE := outgoingChartLapse (Icc 0 W) H d.lapse
    let rE := outgoingChartField H d.radius
    let φE := outgoingChartField H d.scalar
    IsDoubleNullSolution 3 Λ (exteriorRectangle a t W) ΩE rE φE ∧
    (∀ V ∈ Icc 0 V₀,
      rE (t, T V) = rb (t, V) ∧ φE (t, T V) = (1 - ε) * φb (t, V) ∧
      ΩE (t, T V) = |t| ^ (-ε * c ^ 2 * (2 - ε)) * Ωb (t, V)) ∧
    (let F := tildeVMap (b0P n a V₀) c t ε Ωb rb
     let H := K ∘ Function.invFunOn F (Icc Vε V₀)
     let Q := kR a t (F Vε) (F V₀)
     let ΩT := outgoingChartLapse (Icc (F Vε) (F V₀)) H d.lapse
     let rT := outgoingChartField H d.radius
     let φT := outgoingChartField H d.scalar
     let S2V := strip2 a t Vε
     let α := alphaC c
     let N : ℝ := n
     (∀ p ∈ S2V,
            let q : ℝ × ℝ := (p.1, F p.2)
            let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (ΩT q')
            CStrip⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) ≤ partialV Q rT q ∧
            partialV Q rT q ≤ CStrip * (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) ∧
            CStrip⁻¹ * |p.1| ^ (c ^ 2) ≤ ΩT q ∧ ΩT q ≤ CStrip * |p.1| ^ (c ^ 2) ∧
            |partialV Q (partialV Q (partialV Q lΩTε)) q| ≤
              CStrip * |t| ^ (-(1 / (4 * N - 2))) *
                (|p.1| ^ (3 * c ^ 2 + 3) + |q.2| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |q.2| ^ (N - 3) * |t| ^ (-(1 / 2) : ℝ)) ∧
            |partialV Q (partialV Q (partialV Q (partialV Q rT))) q| ≤
              CStrip * |t| ^ (-(1 / (4 * N - 2))) *
                (|p.1| ^ (4 * c ^ 2 + 5) +
                  |p.1| ^ (c ^ 2 + 2) * |q.2| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |q.2| ^ (N - 3) +
                  (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) * |q.2| ^ (N - 3) *
                    |t| ^ (-(1 / 2) : ℝ))) ∧
     (∀ p ∈ S2V,
            let u := p.1
            let qε : ℝ × ℝ := (u, F p.2)
            let γTε := lapseGamma Q ΩT rT
            let γV_bg := lapseGamma (b0P n a V₀) Ωb rb
            let γBarTε := lapseGammaBar Q rT
            let γBarV_bg := lapseGammaBar (b0P n a V₀) rb
            |γTε qε - γV_bg p| ≤
              CStrip * (ε * |u| ^ (-2 - η) + ε * |(F Vε)| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 Q rT γTε qε - bondiDr1 (b0P n a V₀) rb γV_bg p| ≤
              CStrip * (ε * |u| ^ (-3 - η) + ε * |(F Vε)| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 Q rT γTε qε - bondiDr2 (b0P n a V₀) rb γV_bg p| ≤
              CStrip * (ε * |u| ^ (-4 - η) + ε * |(F Vε)| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |γBarTε qε - γBarV_bg p| ≤ CStrip * (ε * |u| ^ (2 - η)) ∧
            |bondiDr1 Q rT γBarTε qε - bondiDr1 (b0P n a V₀) rb γBarV_bg p| ≤
              CStrip * (ε * |u| ^ (-1 - η) + ε * |(F Vε)| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 Q rT γBarTε qε - bondiDr2 (b0P n a V₀) rb γBarV_bg p| ≤
              CStrip * (ε * |u| ^ (-2 - η) + ε * |(F Vε)| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 Q rT φT qε - (1 - ε) * bondiDr1 (b0P n a V₀) rb φb p| ≤
              CStrip * (ε * |u| ^ (-1 - η) + ε * |(F Vε)| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 Q rT φT qε - (1 - ε) * bondiDr2 (b0P n a V₀) rb φb p| ≤
              CStrip * (ε * |u| ^ (-2 - η) + ε * |(F Vε)| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |partialU Q φT qε - (1 - ε) * partialU (b0P n a V₀) φb p| ≤
              CStrip * (ε * |u| ^ (1 - α - η)) ∧
            |bondiDr1 Q rT (partialU Q φT) qε -
                (1 - ε) * bondiDr1 (b0P n a V₀) rb (partialU (b0P n a V₀) φb) p| ≤
              CStrip * (ε * |u| ^ (-2 - η) + ε * |(F Vε)| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)))) ∧
    (let F := tildeVMap (b0P n a V₀) c t ε Ωb rb
     let H := K ∘ Function.invFunOn F (Icc Vε V₀)
     let Q := kR a t (F Vε) (F V₀)
     let ΩT := outgoingChartLapse (Icc (F Vε) (F V₀)) H d.lapse
     let rT := outgoingChartField H d.radius
     let φT := outgoingChartField H d.scalar
     let RExtT := exteriorRectangle a t (F V₀)
     let RExtSharp := exteriorRectangle a t VSharp
     let P_bg := regionIIV n c Λ a ∪ regionExt a V₀
     let α := alphaC c
     (∀ p ∈ RExtT,
            |rT p - -p.1 / 2| ≤ CExt * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU Q rT p + 1 / 2| ≤ CExt * |p.1| ^ (c ^ 2 + 1) ∧
            CExt⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV Q rT p ∧
            partialV Q rT p ≤ CExt * |p.1| ^ (c ^ 2 + 2) ∧
            CExt⁻¹ * |p.1| ^ (c ^ 2) ≤ ΩT p ∧ ΩT p ≤ CExt * |p.1| ^ (c ^ 2) ∧
            |bondiDr1 Q rT φT p| ≤ CExt * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 Q rT φT p| ≤ CExt * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 Q rT φT p| ≤ CExt * |p.1| ^ (-3 : ℝ)) ∧
     (∀ p ∈ RExtSharp,
            let γTε := lapseGamma Q ΩT rT
            let γV_bg := lapseGamma P_bg ΩV rV
            let γBarTε := lapseGammaBar Q rT
            let γBarV_bg := lapseGammaBar P_bg rV
            |γTε p - γV_bg p| ≤ CExt * (ε * |p.1| ^ (-2 - 2 * η)) ∧
            |bondiDr1 Q rT γTε p - bondiDr1 P_bg rV γV_bg p| ≤
              CExt * (ε * |p.1| ^ (-3 - 2 * η)) ∧
            |bondiDr2 Q rT γTε p - bondiDr2 P_bg rV γV_bg p| ≤
              CExt * (ε * |p.1| ^ (-4 - 2 * η)) ∧
            |γBarTε p - γBarV_bg p| ≤
              CExt * (ε * (|p.1| ^ (2 - 2 * η) + p.2 * |p.1| ^ (c ^ 2 + 1 - 2 * η))) ∧
            |bondiDr1 Q rT γBarTε p - bondiDr1 P_bg rV γBarV_bg p| ≤
              CExt * (ε * |p.1| ^ (-1 - 2 * η)) ∧
            |bondiDr2 Q rT γBarTε p - bondiDr2 P_bg rV γBarV_bg p| ≤
              CExt * (ε * |p.1| ^ (-2 - 2 * η)) ∧
            |bondiDr1 Q rT φT p - (1 - ε) * bondiDr1 P_bg rV φV p| ≤
              CExt * (ε * |p.1| ^ (-1 - 2 * η)) ∧
            |bondiDr2 Q rT φT p - (1 - ε) * bondiDr2 P_bg rV φV p| ≤
              CExt * (ε * |p.1| ^ (-2 - 2 * η)) ∧
            |partialU Q φT p - (1 - ε) * partialU P_bg φV p| ≤
              CExt * (ε * |p.1| ^ (1 - α - 2 * η)) ∧
            |bondiDr1 Q rT (partialU Q φT) p -
                (1 - ε) * bondiDr1 P_bg rV (partialU P_bg φV) p| ≤
              CExt * (ε * |p.1| ^ (-2 - 2 * η)))) ∧
    (let F := tildeVMap (b0P n a V₀) c t ε Ωb rb
     let H := K ∘ Function.invFunOn F (Icc Vε V₀)
     let D := kR a t (F Vε) (F V₀)
     let rT := outgoingChartField H d.radius
     let φT := outgoingChartField H d.scalar
     let P := regionIIV n c Λ a ∪ regionExt a V₀
     (∀ w ∈ Icc (F Vε) VSharp, ∃ v, (a,v) ∈ P ∧ rT (a,w) = rV (a,v)) ∧
     ∀ w v, w ∈ Icc (F Vε) VSharp → (a,v) ∈ P → rT (a,w) = rV (a,v) →
       |φT (a,w) - φV (a,v)| ≤ CIn * ε ∧
       |bondiDr1 D rT φT (a,w) - bondiDr1 P rV φV (a,v)| ≤ CIn * ε ∧
       |bondiDr2 D rT φT (a,w) - bondiDr2 P rV φV (a,v)| ≤ CIn * ε) ∧
    let rIn := |a| / 16
    ∃ φdata : ℝ → ℝ, 0 < rIn ∧ ContDiffOn ℝ 3 φdata (Icc 0 rIn) ∧
      rIn < rE (a, VSharp) ∧
      (∀ v ∈ Icc a (K V₀), d.radius (a, v) ≤ rIn → d.scalar (a, v) = φdata (d.radius (a, v))) ∧
      (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ), IsMaximalDevelopment 3 Λ rIn φdata D Ω r φ) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn φdata D Ω r φ → ¬ FormsSingularity rIn D := by
  let η₀ := min (1 / (4 * (n : ℝ))) ((2 - b0alpha n) / 40)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hα : 0 < 2 - b0alpha n := (b0Par_two_sub_alpha n hn).2.1
  have hη₀ : 0 < η₀ := lt_min (by positivity) (by positivity)
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη Cbg hCbg
  have hηS : η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC (b0c n)) / 40)) :=
    ⟨hη.1, hη.2.le⟩
  have hηE : η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - b0alpha n) / 4)) :=
    ⟨hη.1, hη.2.le.trans (min_le_min_left _ (by linarith))⟩
  let CE := max Cbg 1
  have hCE : 1 ≤ CE := le_max_right _ _
  have hκ : 0 < kappaLN n (b0c n) Λ := by
    have hΛ' := abs_pos.mpr hΛ.ne
    unfold kappaLN
    positivity
  obtain ⟨UE, hUE, _, VE, hVE, hVE₁, CExt, hCExt, hApplyExterior⟩ := hExterior n hn Λ hΛ η hηE CE hCE
  obtain ⟨US, hUS, hUS₁, _, _, _, CStrip, hCStrip, _, _, hApplyStrip⟩ := hStrip n hn Λ hΛ η hηS Cbg hCbg
  obtain ⟨UB, hUB, hBuildBg⟩ := mainNoncollapsing_fullBackground n hn Λ hΛ
  obtain ⟨UD, hUD, hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let U := min (min UE US) (min UB UD)
  refine ⟨U, lt_min (lt_min hUE hUS) (lt_min hUB hUD), VE, hVE, CStrip, hCStrip, CExt, hCExt, ?_⟩
  intro a ha V₀ hV Ω r φ ΩV rV φV hBg c κ CE' VSharp Ωb rb φb
  have hSmall {s : ℝ} (hs : U ≤ s) : a ∈ Ico (-s) 0 :=
    ⟨(neg_le_neg hs).trans ha.1, ha.2⟩
  obtain ⟨hB0, hFields, hPaperFields⟩ := hBuildBg a
    (hSmall ((min_le_right _ _).trans (min_le_left _ _))) V₀ hV.1 Cbg Ω r φ ΩV rV φV hBg
  have hDP : CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a = b0D a :=
    hDomain c (b0c_sq_eq n hn) a
    (hSmall ((min_le_right _ _).trans (min_le_right _ _)))
  have hBgB := mainNoncollapsing_fullBackgroundPredicate hΛ hBg hDP hFields hPaperFields
  have hPaper : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D a)
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) := hDP ▸ hBgB.1
  have hCentre : HasCenterData (b0D a) (phiCenterLog c)
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) := hDP ▸ hBgB.2.1
  have hRows := mainNoncollapsing_exteriorBackground hV.1 hBgB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hLo, hUp, _⟩ :=
    hRows (a, 0) ⟨le_rfl, ha.2, le_rfl, hV.1.le⟩
  have hCbg₁ : 1 ≤ Cbg := by
    have hPow : 0 < |a| ^ (b0c n ^ 2) := Real.rpow_pos_of_pos (abs_pos.mpr ha.2.ne) _
    have hInv : Cbg⁻¹ ≤ Cbg := le_of_mul_le_mul_right (hLo.trans hUp) hPow
    by_contra! hLt
    have hOne : 1 < Cbg⁻¹ := by
      simpa only [inv_one] using (inv_lt_inv₀ one_pos hCbg).2 hLt
    exact hLt.not_ge (hOne.le.trans hInv)
  have hCECbg : CE = Cbg := max_eq_left hCbg₁
  have hCurve : HasCurveCData c Λ a (b0D a) CE
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) := by
    rw [hCECbg]
    exact hDP ▸ hBgB.2.2.1
  have hSlope : ∀ p ∈ b0D a, 0 < partialV (b0D a) (rb ∘ toUV n) p :=
    hDP ▸ hBgB.2.2.2.2.2.1
  have hBgCE : IsSection3to5Background n c Λ a V₀ CE
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) Ωb rb φb :=
    hCECbg.symm ▸ hBgB
  have hSharp : VSharp ∈ Ioc 0 (min (min 1 (κ / (2 * CE)) * (4 : ℝ) ^ (-(c ^ 2 + 2)) * V₀ / 2) V₀) := by
    refine ⟨lt_min ?_ hV.1, le_rfl⟩
    exact div_pos (mul_pos (mul_pos (lt_min one_pos (div_pos hκ (by positivity)))
      (Real.rpow_pos_of_pos (by norm_num) _)) hV.1) two_pos
  obtain ⟨εE, hεE, _, CInE, hCInE, hE⟩ := hApplyExterior a
    (hSmall ((min_le_left _ _).trans (min_le_left _ _))) V₀ hV Ωb rb φb
    hB0 hPaper hCentre hCurve (mainNoncollapsing_exteriorBackground hV.1 hBgCE) VSharp hSharp
  have haS := hSmall ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨CInS, hCInS, hS⟩ := hApplyStrip a haS
  obtain ⟨εS, hεS, _, hS⟩ := hS V₀ ⟨hV.1, hV.2.trans hVE₁⟩
  have haHalf : a / 2 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith only [haS.1, hUS₁], div_neg_of_neg_of_pos ha.2 two_pos⟩
  have hHalf : 0 < eps1 (a / 2) := by
    apply one_div_pos.mpr
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (abs_pos.mpr haHalf.2.ne), one_mul, abs_of_neg haHalf.2]
    linarith only [haHalf.1]
  let curve := b0VC n Λ a
  let mid := curve / 2
  have hCurveNeg : curve < 0 := b0Vchart_neg (b0vC_neg n hΛ ha.2)
  have hMid : mid ∈ Ioo curve 0 := by
    dsimp only [mid]
    constructor <;> linarith only [hCurveNeg]
  have hVStrict : VSharp < V₀ := by
    apply (min_le_left _ _).trans_lt
    have h₁ := min_le_left (1 : ℝ) (κ / (2 * CE))
    have h₂ : (4 : ℝ) ^ (-(c ^ 2 + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
    have hK₁ : min 1 (κ / (2 * CE)) * (4 : ℝ) ^ (-(c ^ 2 + 2)) ≤ 1 :=
      calc
        _ ≤ 1 * (4 : ℝ) ^ (-(c ^ 2 + 2)) :=
          mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg (by norm_num) _)
        _ ≤ 1 := by rwa [one_mul]
    have h := mul_le_mul_of_nonneg_right hK₁ hV.1.le
    linarith only [h,hV.1]
  obtain ⟨_,hRMono,_,_⟩ := mainNoncollapsing_incomingBackgroundRange hn hΛ ha.2 hV.1.le hBg
  have hMidMem : mid ∈ Icc curve V₀ := ⟨hMid.1.le,(hMid.2.trans hV.1).le⟩
  have hCutMem : VSharp ∈ Icc curve V₀ := ⟨(hCurveNeg.trans hSharp.1).le,hVStrict.le⟩
  have hGapL : 0 < rV (a,mid) - rV (a,curve) :=
    sub_pos.mpr (hRMono ⟨le_rfl,(hCurveNeg.trans hV.1).le⟩ hMidMem hMid.1)
  have hGapR : 0 < rV (a,V₀) - rV (a,VSharp) :=
    sub_pos.mpr (hRMono hCutMem ⟨(hCurveNeg.trans hV.1).le,le_rfl⟩ hVStrict)
  obtain ⟨M,hM,δ,hδ,_,hSourceWidth⟩ := RrChainC.strip2B_sourceWidth hn hΛ
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  let ρ := (c^2 + 2) / (2 * (n : ℝ))
  obtain ⟨e,he,hExp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (bn01_rpow_le_eps (show 0 < ρ by
    dsimp [ρ]; positivity))
  let B := CExt * |a| ^ (c^2 + 2 - 2 * η)
  have hB : 0 < B := mul_pos hCExt (Real.rpow_pos_of_pos (abs_pos.mpr ha.2.ne) _)
  let gate := min (min δ e) (min (-mid / M) (min (2 * (rV (a,mid) - rV (a,curve)) / CStrip)
    ((rV (a,V₀) - rV (a,VSharp)) / B)))
  have hGate : 0 < gate := lt_min (lt_min hδ he)
    (lt_min (div_pos (neg_pos.mpr hMid.2) hMpos)
      (lt_min (div_pos (mul_pos two_pos hGapL) (zero_lt_one.trans_le hCStrip)) (div_pos hGapR hB)))
  let basic := min (min εE εS) (eps1 (a / 2))
  refine ⟨min basic gate, lt_min (lt_min (lt_min hεE hεS) hHalf) hGate,
    max CInS CInE, hCInS.trans_le (le_max_left _ _), ?_⟩
  intro ε hε t v Vε T datum
  have hεB : ε < basic := hε.2.trans_le (min_le_left _ _)
  have hεGate : ε < gate := hε.2.trans_le (min_le_right _ _)
  have hεCore := hεB.trans_le (min_le_left _ _)
  have hε' : ε ∈ Ioo 0 εS := ⟨hε.1, hεCore.trans_le (min_le_right _ _)⟩
  have hTimeHalf := (bn01_between_iff haHalf.2 haHalf.1 hε.1).mpr
    (hεB.trans_le (min_le_right _ _))
  obtain ⟨K, J, O, G, XL, d, hMax, hJ, hK, hKChart, _, hTrace, hNeg, _, hO, hO₀, hODE,
    Di, E, _, _, _, _, hED, hEΩ, hER, _, hETrace, hat, htv, hVε, hw₂, hKV, hBSub, _, hStripSol, hStripSol₂,
    _, hχ, _, _, _, _, _, _, hRowsS, hDiffS, hInS⟩ :=
    hS Ωb rb φb hBgB hB0 ε hε'
  have ht := uEps_neg hε.1
  have hv : v < 0 := by
    have hCoeff := RrChainA.rrP_curveCoefficient_pos (c := c) (eps := ε) hΛ
    have hPower := Real.rpow_pos_of_pos (abs_pos.mpr ht.ne)
      (1 + alphaEps c ε / (cEps c ε) ^ 2)
    simpa only [v, epsilonSeam, vCurveEps, curveCoeffEps, neg_mul] using
      neg_lt_zero.mpr (mul_pos hCoeff hPower)
  have hGTrace (V : ℝ) (hV : V ∈ Icc Vε V₀) : G V = E.OmegaEpsSq (t, V) := by
    rw [hETrace V hV]
    have hLower : b0VGamma n t ≤ Vε := by
      exact (b0Vchart_le_iff (by omega : 1 ≤ n) ht hv).2 htv.le
    exact (hTrace V ⟨hLower.trans hV.1, hV.2⟩).2.1.symm
  have hScale := mainNoncollapsing_terminalData hn ha.2 ⟨hat.le, ht⟩ hV.1
    (hPaper 3 (by norm_num)) hB0 hCentre hSlope hO hO₀ hODE hNeg E hVε hED hEΩ hER hGTrace
  have hTerminal : ∀ V ∈ Icc (b0VGamma n t) V₀,
      let s := partialV (b0P n a V₀) rb (t, V)
      let γ := Gt36.bondiGamma (b0P n a V₀) Ωb rb (t, V)
      d.radius (t, K V) = rb (t, V) ∧ d.scalar (t, K V) = (1 - ε) * φb (t, V) ∧
      d.lapse (t, K V) * J V = (2 : ℝ) ^ (ε * (2 - ε)) * γ ^ ((1 - ε) ^ 2) * s := by
    intro V hV s γ
    obtain ⟨hr, hg, hφ⟩ := hTrace V hV
    exact ⟨hr, hφ, hg.trans (hScale V hV)⟩
  obtain ⟨_, _, hT, hPositive, hWidth, hWide, hCoverage, _, hExteriorSol, hExteriorTrace, hSizeE, hBondiE, _, hDiffE, hBondiDiffE, hInE⟩ := hE ε
    ⟨hε.1, hεCore.trans_le (min_le_left _ _)⟩ K J XL hKChart hJ hK d hMax hTerminal
  have hFull := mainNoncollapsing_fullDomain_of_exteriorCoverage d hat.le hV.1.le
    (le_trans (by positivity : 0 ≤ 2 * VSharp) hWide) hT hCoverage
  have hBgSlope := mainNoncollapsing_fullBackgroundSlope hn ha.2 hV.1 hBgB hB0 hSlope
  have hOld : b0VGamma n t < V₀ := (b0Vchart_neg ht).trans hV.1
  have hOldRay (V : ℝ) (hV : V ∈ Icc (b0VGamma n t) V₀) : (t, V) ∈ b0P n a V₀ :=
    ⟨hat.le, ht, hV.1, hV.2⟩
  have hNewRay (w : ℝ) (hw : w ∈ Icc t (K V₀)) : (t, w) ∈ d.domain :=
    hFull.symm ▸ ⟨hat.le, le_rfl, hw.1, hw.2⟩
  have hTop (w : ℝ) (hw : w ∈ Icc t (K V₀)) : 0 < partialV d.domain d.radius (t, w) := by
    let V := Function.invFunOn K (Icc (b0VGamma n t) V₀) w
    have hV := hKChart.mapsTo_inv hw
    have hInv : K V = w := hKChart.rightInvOn hw
    have hNew := GammaCe.trace_hasDerivWithinAt hNewRay
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hNewRay _ (hKChart.mapsTo hV)))
    have hBgD := GammaCe.trace_hasDerivWithinAt hOldRay
      (hB0.2.2.2.1.differentiableOn (by norm_num) _ (hOldRay _ hV))
    have hChain := hNew.comp V (hJ V).1.hasDerivWithinAt hKChart.mapsTo
    have hChain' := hChain.congr (fun x hx => (hTerminal x hx).1.symm) (hTerminal V hV).1.symm
    have hEq := (uniqueDiffOn_Icc hOld _ hV).eq_deriv _ hChain' hBgD
    rw [← hInv]
    exact (mul_pos_iff_of_pos_right (hJ V).2).mp (hEq.symm ▸ hBgSlope _ (hOldRay _ hV))
  have hRadius := mainNoncollapsing_fullWidthSlope hΛ.le d hFull hTop
  have hX : t ≤ K V₀ := (hKChart.mapsTo ⟨hOld.le, le_rfl⟩).1
  obtain ⟨φdata, hrIn, hRegular, hMargin, hRealize, hExists, hEvery⟩ :=
    mainNoncollapsing_nearCentreFamily hΛ.le ha.2 hTimeHalf.1.le hX d hFull hRadius
  have hUpper := hT.mapsTo_inv (show VSharp ∈ Icc 0 (T V₀) from
    ⟨hPositive.le, (by linarith only [hPositive] : VSharp ≤ 2 * VSharp).trans hWide⟩)
  have hSharpMargin : |a| / 16 < outgoingChartField (K ∘ Function.invFunOn T (Icc 0 V₀)) d.radius
      (a, VSharp) := hMargin _ (hKChart.mapsTo ⟨(b0Vchart_neg ht).le.trans hUpper.1, hUpper.2⟩)
  let F := tildeVMap (b0P n a V₀) c t ε Ωb rb
  let invF := Function.invFunOn F (Icc Vε V₀)
  let Hf := K ∘ invF
  let He := K ∘ Function.invFunOn T (Icc 0 V₀)
  let rT := outgoingChartField Hf d.radius
  let φT := outgoingChartField Hf d.scalar
  let rE := outgoingChartField He d.radius
  let Q := kR a t (F Vε) (F V₀)
  let ΩT := outgoingChartLapse (Icc (F Vε) (F V₀)) Hf d.lapse
  have hL : b0VGamma n t < Vε := (b0Vchart_lt_iff (by omega : 1 ≤ n) ht hv).2 htv
  have hOldS : Icc Vε V₀ ⊆ Icc (b0VGamma n t) V₀ := Icc_subset_Icc_left hL.le
  have hLV := hVε.trans hV.1
  obtain ⟨hFIso, hFDeriv, _, hFZero⟩ := mainNoncollapsing_integralChart (c := c) (ε := ε)
    ht hL hVε hV.1 hB0 (fun _ hV => hOldRay _ hV) hBgSlope
  have hKSmall : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc Vε V₀))
      (Icc Vε V₀) (Icc (K Vε) (K V₀)) :=
    (bnc01_compact_diffeomorphism hLV (hKChart.contDiffOn.mono hOldS)
      (fun V hV => by rw [(hJ V).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hLV V hV)]
                      exact (hJ V).2)).1
  obtain ⟨hJoinedSol,hJoinedSlope,_⟩ :=
    mainNoncollapsing_upperSolution hat hLV hFIso hKSmall (hKV.symm ▸ htv) d hFull hRadius
  have hFTEq : EqOn F T (Icc 0 V₀) :=
    (mainNoncollapsing_fullChart hV.1 ⟨hat.le,ht⟩ hB0).2
  have hTopEq : F V₀ = T V₀ := hFTEq ⟨hV.1.le,le_rfl⟩
  have hSharpW : VSharp ≤ F V₀ := hTopEq.symm ▸
    (show VSharp ≤ 2 * VSharp by linarith only [hPositive]).trans hWide
  have hFNeg : F Vε < 0 := hFZero ▸ hFIso.strictMonoOn ⟨le_rfl,hLV.le⟩ ⟨hVε.le,hV.1.le⟩ hVε
  have hExtIdFull (w : ℝ) (hw : w ∈ Icc 0 (T V₀)) : Hf w = He w := by
    have hz := hT.mapsTo_inv hw
    have hEq := (hFTEq hz).trans (hT.rightInvOn hw)
    have hInv := hFIso.leftInvOn (show Function.invFunOn T (Icc 0 V₀) w ∈ Icc Vε V₀ from
      ⟨hVε.le.trans hz.1,hz.2⟩)
    change invF (F (Function.invFunOn T (Icc 0 V₀) w)) =
      Function.invFunOn T (Icc 0 V₀) w at hInv
    change F (Function.invFunOn T (Icc 0 V₀) w) = w at hEq
    rw [hEq] at hInv
    exact congrArg K hInv
  have hExtId (w : ℝ) (hw : w ∈ Icc 0 VSharp) : Hf w = He w :=
    hExtIdFull w ⟨hw.1,hw.2.trans (hTopEq ▸ hSharpW)⟩
  let EP := exteriorRectangle a t (T V₀)
  let P := regionIIV n c Λ a ∪ regionExt a V₀
  let Ωe := outgoingChartLapse (Icc 0 (T V₀)) He d.lapse
  let φE := outgoingChartField He d.scalar
  have hEP : EP ⊆ Q := fun _ hp =>
    ⟨hp.1,hFNeg.le.trans hp.2.1,hTopEq.symm ▸ hp.2.2⟩
  have hWPos : 0 < T V₀ := hPositive.trans_le (hTopEq ▸ hSharpW)
  have hDerFull := (exteriorOutgoingChart_compose hFIso hKSmall).contDiffOn.differentiableOn (by norm_num)
  have hEqΩE : EqOn Ωe ΩT EP := fun p hp =>
    mainNoncollapsing_restrictOutgoingLapse
      (Icc_subset_Icc hFNeg.le hTopEq.symm.le) (uniqueDiffOn_Icc hWPos)
      (fun w hw => (hExtIdFull w hw).symm) hDerFull p hp.2
  have hEqRE : EqOn rE rT EP := fun p hp =>
    congrArg (fun z => d.radius (p.1,z)) (hExtIdFull p.2 hp.2).symm
  have hEqPE : EqOn φE φT EP := fun p hp =>
    congrArg (fun z => d.scalar (p.1,z)) (hExtIdFull p.2 hp.2).symm
  have hExteriorM2 := mainNoncollapsing_exteriorM2 (c := c) (C := CExt) hat hWPos hJoinedSol
    (fun p hp => (hJoinedSlope p hp).2) hEP hExteriorSol hEqΩE hEqRE hEqPE
    (fun p hp => by
      obtain ⟨hR,hU,hLo,hHi,_,hΩlo,hΩhi,_⟩ := hSizeE p hp
      exact ⟨hR,hU,hLo,hHi,hΩlo,hΩhi,
        fun j hj => ((hBondiE.2 p hp).2.2.2.2 j hj).2.2.1⟩)
  have hPsub : P ⊆ b0P n a V₀ := by
    rintro p (hp | hp)
    · obtain ⟨(q : ℝ × ℝ),hq,rfl⟩ := hp
      have hqD : q ∈ b0D a := hDP ▸ Or.inr hq
      have hqU := hqD.2.1.trans_lt hqD.2.2
      exact ⟨hqD.1,hqU,(b0Vchart_le_iff (by omega : 1 ≤ n) hqU hqD.2.2).2 hqD.2.1,
        (b0Vchart_neg hqD.2.2).le.trans hV.1.le⟩
    · exact ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hExteriorM2' (p : ℝ × ℝ) (hp : p ∈ exteriorRectangle a t (F V₀)) := by
    have hp' : p ∈ exteriorRectangle a t (T V₀) := by rwa [← hTopEq]
    exact hExteriorM2 p hp'
  have hDiffPred (p : ℝ × ℝ) (hp : p ∈ exteriorRectangle a t VSharp) :=
    hBondiDiffE p hp
  have hExteriorM3 (p : ℝ × ℝ) (hp : p ∈ exteriorRectangle a t VSharp) := by
    have hpE : p ∈ EP := ⟨hp.1,hp.2.1,hp.2.2.trans (hTopEq ▸ hSharpW)⟩
    have hpP : p ∈ P := Or.inr ⟨hp.1.1,hp.1.2.trans_lt ht,hp.2.1,hp.2.2.trans hVStrict.le⟩
    have hpU := hp.1.2.trans_lt ht
    have hSlice : BondiConv2.fixedUSlice (b0P n a V₀) p.1 = Icc (b0VGamma n p.1) V₀ := by
      ext z
      exact ⟨fun hz => hz.2.2,fun hz => ⟨hp.1.1,hpU,hz.1,hz.2⟩⟩
    obtain ⟨hΓ,hG,hGF,hN,hUF⟩ := hDiffPred p hp
    exact mainNoncollapsing_exteriorM3 (α := alphaC c) (N := c^2) hat hWPos hJoinedSol hB0
      (fun p hp => (hJoinedSlope p hp).2) hBgSlope hPsub hBg.2.2.2.1.2.1
      hFields.1.symm hFields.2.1.symm hFields.2.2.symm
      hEP hExteriorSol hEqΩE hEqRE hEqPE p _ _ hpE hpP
      ((b0Vchart_neg hpU).trans hV.1) hSlice hΓ hG hGF hN hUF
  have hJoinedSlice : MapsTo (fun w => (a,w)) (Icc (F Vε) VSharp) Q :=
    fun _ hw => ⟨⟨le_rfl,hat.le⟩,hw.1,hw.2.trans hSharpW⟩
  have hBgSlice (z : ℝ) := mainNoncollapsing_incomingBackgroundSlice hn hΛ ha.2 hV.1.le (V := z)
  have hCurvePaper : b0vC n Λ a ∈ Ico a 0 := by
    have hp : (a,b0vC n Λ a) ∈ CriticalCollapse.regionII c Λ a :=
      B0ChainA.hyp51_frozen_region hn Λ a ▸
        (show (a,b0vC n Λ a) ∈ B0.regionII n Λ a from
          ⟨le_rfl,ha.2,le_rfl,b0vC_neg n hΛ ha.2⟩)
    have h := show (a,b0vC n Λ a) ∈ b0D a from hDP ▸ Or.inr hp
    exact h.2
  have hLL : b0VGamma n a ≤ curve :=
    (b0Vchart_le_iff (by omega : 1 ≤ n) ha.2 hCurvePaper.2).2 hCurvePaper.1
  have hVεMem : Vε ∈ Icc (b0VGamma n a) V₀ := by
    have hh := (hBSub (show (a,Vε) ∈ strip2 a t Vε from ⟨le_rfl,hat.le,le_rfl,hVε.le⟩)).1
    exact ⟨hh.2.2.1,hh.2.2.2⟩
  have hMidVE : mid ≤ Vε := by
    have hδ' := hεGate.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have he' := hεGate.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hSmall := (hSourceWidth c ε (b0c_sq_eq n hn) hε.1 hδ').2.2
    have hPow : |t| ^ ρ ≤ ε := hExp ⟨hε.1,he'⟩
    have hle : |Vε| ≤ M * ε := hSmall.trans (mul_le_mul_of_nonneg_left hPow hMpos.le)
    have hεM := (lt_div_iff₀ hMpos).1 (hεGate.trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
    rw [abs_of_neg hVε] at hle
    linarith only [hle,hεM]
  have hVεCurve : Vε ∈ Icc curve V₀ := ⟨hMid.1.le.trans hMidVE,hVεMem.2⟩
  have hMidR : rV (a,mid) ≤ rb (a,Vε) := by
    have hEq : rb (a,Vε) = rV (a,Vε) := hFields.2.1 ((hBgSlice _).2 hVεCurve)
    exact hEq.symm ▸ hRMono.monotoneOn hMidMem hVεCurve hMidVE
  let S := strip2 a t (F Vε)
  have hχ' : IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vε 0))
      (Icc Vε 0) (Icc (F Vε) 0) := hχ
  let r₂ := outgoingChartField (K ∘ Function.invFunOn F (Icc Vε 0)) d.radius
  let φ₂ := outgoingChartField (K ∘ Function.invFunOn F (Icc Vε 0)) d.scalar
  have hAtStrip (w : ℝ) (hw : w ∈ Icc (F Vε) 0) :
      invF w = Function.invFunOn F (Icc Vε 0) w := by
    have hz := hχ'.mapsTo_inv hw
    have h := hFIso.leftInvOn (show Function.invFunOn F (Icc Vε 0) w ∈ Icc Vε V₀
      from ⟨hz.1,hz.2.trans hV.1.le⟩)
    change invF (F (Function.invFunOn F (Icc Vε 0) w)) =
      Function.invFunOn F (Icc Vε 0) w at h
    rwa [hχ'.rightInvOn hw] at h
  let Ω₂ : ℝ × ℝ → ℝ := fun p =>
    let z := Function.invFunOn F (Icc Vε 0) p.2
    d.lapse (p.1,K z) * derivWithin K (Icc Vε 0) z *
      Real.exp (-RrChainC.coneLogJacobian E (c^2) z)
  have hSSub : S ⊆ Q := fun _ hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2.1,hp.2.2.2.trans
    (hPositive.le.trans hSharpW)⟩
  have hΩEq : EqOn Ω₂ ΩT S := by
    intro p hp
    apply mainNoncollapsing_negativeOutgoingLapse hVε hV.1 hFIso hχ'
      (fun z => (hJ z).1) ?_ p hp.2.2
    intro V hV'
    have h := hFDeriv V ⟨hV'.1,hV'.2.trans hV.1.le⟩
    change derivWithin F (Icc Vε V₀) V =
      (2 * |t| ^ (c ^ 2) / Gt36.bondiGamma (b0P n a V₀) Ωb rb (t,V)) ^ (ε * (2 - ε)) at h
    rw [h]
    simp only [RrChainC.coneLogJacobian,hED,hEΩ,hER,Gt36.bondiGamma,t]
  have hREq : EqOn r₂ rT S := fun p hp =>
    congrArg (fun v => d.radius (p.1,K v)) (hAtStrip p.2 hp.2.2).symm
  have hPEq : EqOn φ₂ φT S := fun p hp =>
    congrArg (fun v => d.scalar (p.1,K v)) (hAtStrip p.2 hp.2.2).symm
  have hIsoMap (p : ℝ × ℝ) (hp : p ∈ strip2 a t Vε) : (p.1,F p.2) ∈ S :=
    ⟨hp.1,hp.2.1,hχ'.mapsTo hp.2.2⟩
  have hPointwise := mainNoncollapsing_secondStripM2 (c := c) (N := (n : ℝ)) (t := t)
    hJoinedSol hStripSol₂ hSSub hΩEq hREq (fun p hp => by
      obtain ⟨_,_,hLo,hHi,_,_,hΩlo,hΩhi,_,_,_,_,_,_,_,h3,h4,_⟩ := hRowsS p hp
      have hExpEq : (-(1 / (4 * (n : ℝ) - 2))) = -1 / (4 * (n : ℝ) - 2) := by ring
      exact ⟨hLo,hHi,hΩlo,hΩhi,by simpa only [hExpEq] using h3,
        by simpa only [hExpEq] using h4⟩)
  have hS2M2 (p : ℝ × ℝ) (hp : p ∈ strip2 a t Vε) :=
    hPointwise (p.1,F p.2) (hIsoMap p hp)
  have hS2M3 (p : ℝ × ℝ) (hp : p ∈ strip2 a t Vε) := by
    obtain ⟨hKDiff,hBar,hScalar⟩ := hDiffS.1 p.1 ⟨hp.1,hp.2.1⟩ p.2 hp.2.2
    exact mainNoncollapsing_secondStripM3 (α := alphaC c) (η := η) (p := p)
      (rem := ε * |F Vε| ^ (1 / 2 : ℝ) * |p.1| ^ (-20 : ℝ))
      hJoinedSol hStripSol₂.2.1 hSSub (fun q hq => (hJoinedSlope q hq).2)
      hΩEq hREq hPEq (hIsoMap p hp) hKDiff hBar hScalar
  have hAtSeam : invF (F Vε) = Vε := hFIso.leftInvOn ⟨le_rfl,hLV.le⟩
  have hAtLocalSeam : Function.invFunOn F (Icc Vε 0) (F Vε) = Vε :=
    hχ'.leftInvOn ⟨le_rfl,hVε.le⟩
  have hEStrip : |rT (a,F Vε) - rb (a,Vε)| ≤ CStrip * ε / 2 := by
    have hRows := fun u (hu : u ∈ Icc a t) => (hDiffS.1 u hu Vε ⟨le_rfl,hVε.le⟩).2
    have hRray : MapsTo (fun u => (u,F Vε)) (Icc a t) S :=
      fun _ hu => ⟨hu.1,hu.2,le_rfl,hFNeg.le⟩
    have hBray : MapsTo (fun u => (u,Vε)) (Icc a t) (b0P n a V₀) := fun u hu =>
      (hBSub (show (u,Vε) ∈ strip2 a t Vε from ⟨hu.1,hu.2,le_rfl,hVε.le⟩)).1
    have hTerm := hTerminal Vε (hOldS ⟨le_rfl,hLV.le⟩)
    have hR : ∀ u, r₂ (u,F Vε) = d.radius (u,K Vε) := by
      intro u
      change d.radius (u,K (Function.invFunOn F (Icc Vε 0) (F Vε))) = _
      rw [hAtLocalSeam]
    have hP : ∀ u, φ₂ (u,F Vε) = d.scalar (u,K Vε) := by
      intro u
      change d.scalar (u,K (Function.invFunOn F (Icc Vε 0) (F Vε))) = _
      rw [hAtLocalSeam]
    have hα₀ : 0 ≤ b0alpha n := by unfold b0alpha; positivity
    have hη2 : η ≤ 2 := hηE.2.trans ((min_le_right _ _).trans (by linarith))
    have hηW : 0 < 2 - b0alpha n - η := by
      have h := hηE.2.trans (min_le_right _ _)
      linarith
    have hErr := (RrChainD.strip2_terminalRadiusScalarShifts hat.le ht
      (show -1 ≤ a by linarith only [haS.1,hUS₁]) hε.1.le
      (zero_lt_one.trans_le hCStrip).le hη2 hηW
      (hStripSol₂.2.2.2.1.differentiableOn (by norm_num))
      (hB0.2.2.2.1.differentiableOn (by norm_num))
      (hStripSol₂.2.2.2.2.1.differentiableOn (by norm_num))
      (hB0.2.2.2.2.1.differentiableOn (by norm_num))
      hRray hBray ((hR t).trans hTerm.1) ((hP t).trans hTerm.2.1)
      (fun u hu => (hRows u hu).1) (fun u hu => (hRows u hu).2)).1
    change |d.radius (a,K (invF (F Vε))) - rb (a,Vε)| ≤ _
    rwa [hAtSeam, ← hR a]
  have hLeftMargin : rV (a,curve) ≤ rT (a,F Vε) := by
    have h := (lt_div_iff₀ (zero_lt_one.trans_le hCStrip)).1 (hεGate.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith only [h, (abs_le.mp hEStrip).1,hMidR]
  have hRightMargin : rT (a,VSharp) ≤ rV (a,V₀) := by
    have hp : (a,VSharp) ∈ exteriorRectangle a t VSharp := ⟨⟨le_rfl,hat.le⟩,hPositive.le,le_rfl⟩
    have hErr := (hDiffE (a,VSharp) hp).1
    have hErr' : |rT (a,VSharp) - rV (a,VSharp)| ≤ ε * B := by
      have hEq : rT (a,VSharp) = rE (a,VSharp) :=
        congrArg (fun z => d.radius (a,z)) (hExtId VSharp ⟨hPositive.le,le_rfl⟩)
      have hRB : rb (a,VSharp) = rV (a,VSharp) := hFields.2.1 ((hBgSlice _).2 hCutMem)
      rw [hEq, ← hRB]
      simpa only [B,mul_left_comm CExt ε,mul_assoc] using hErr
    have h := (lt_div_iff₀ hB).1 (hεGate.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    linarith only [h,(abs_le.mp hErr').2]
  let f₂ := fun ρ => φ₂ (Function.invFunOn (Gt36.bondiMap r₂) S (a,ρ))
  let I := Icc a (He VSharp)
  let R := fun ξ => d.radius (a,ξ)
  let fE := fun ρ => d.scalar (a,Function.invFunOn R I ρ)
  have hStripSlice : BondiConv2.fixedUSlice S a = Icc (F Vε) 0 := by
    ext z
    exact ⟨fun hz => hz.2.2,fun hz => ⟨le_rfl,hat.le,hz.1,hz.2⟩⟩
  have hStripMono := (NonColl.incomingConeBondiJetIdentities hFNeg hJoinedSol.2.1
    (hJoinedSlice.mono (Icc_subset_Icc_right hPositive.le) Subset.rfl)
    (hJoinedSol.2.2.2.1.of_le (by norm_num)) (hJoinedSol.2.2.2.2.1.of_le (by norm_num))
    (fun _ hw => (hJoinedSlope _ (hJoinedSlice ⟨hw.1,hw.2.trans hPositive.le⟩)).2)).1
  have hStripTrace (w : ℝ) (hw : w ∈ Icc (F Vε) 0) :
      r₂ (a,w) = rT (a,w) ∧ φ₂ (a,w) = φT (a,w) := by
    change d.radius (a,K (Function.invFunOn F (Icc Vε 0) w)) = d.radius (a,K (invF w)) ∧
      d.scalar (a,K (Function.invFunOn F (Icc Vε 0) w)) = d.scalar (a,K (invF w))
    rw [hAtStrip w hw]
    exact ⟨rfl,rfl⟩
  obtain ⟨hImage₂,hTrace₂⟩ := mainNoncollapsing_incomingBondiImage hStripSlice
    (bijOn_id (Icc (F Vε) 0)) hStripMono hStripTrace
  have hStripCont : ContinuousOn (fun w => rT (a,w)) (Icc (F Vε) 0) :=
    hJoinedSol.2.2.2.1.continuousOn.comp (by fun_prop)
      (hJoinedSlice.mono (Icc_subset_Icc_right hPositive.le) Subset.rfl)
  change BondiConv2.fixedUSlice (Gt36.bondiMap r₂ '' S) a =
    (fun w => rT (a,w)) '' Icc (F Vε) 0 at hImage₂
  rw [hStripCont.image_Icc_of_monotoneOn hFNeg.le hStripMono.monotoneOn] at hImage₂
  have hIncoming₂ : ∀ ρ ∈ Icc (rT (a,F Vε)) (rT (a,0)), ∀ j ≤ 2,
      |iteratedDerivWithin j f₂ (Icc (rT (a,F Vε)) (rT (a,0))) ρ -
        iteratedDerivWithin j (RiiEps.backgroundConeData n a V₀ rb φb) (Icc 0 (rb (a,V₀))) ρ| ≤
        max CInS CInE * ε := by
    intro ρ hρ j hj
    have hs := hInS.2 ρ (hImage₂.symm ▸ hρ) j hj
    change |iteratedDerivWithin j f₂ (BondiConv2.fixedUSlice (Gt36.bondiMap r₂ '' S) a) ρ - _| ≤ _ at hs
    rw [hImage₂] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
  have hIEnd (w : ℝ) (hw : w ∈ Icc 0 VSharp) : He w ∈ I := by
    have hwT : w ∈ Icc 0 (T V₀) := ⟨hw.1,hw.2.trans (hTopEq ▸ hSharpW)⟩
    have hSharpT : VSharp ∈ Icc 0 (T V₀) := ⟨hPositive.le,hTopEq ▸ hSharpW⟩
    have hInvMono := hT.symm.strictMonoOn.monotoneOn hwT hSharpT hw.2
    have hz := hT.mapsTo_inv hwT
    have hCutZ := hT.mapsTo_inv hSharpT
    have hZsub : Icc (0 : ℝ) V₀ ⊆ Icc (b0VGamma n t) V₀ :=
      Icc_subset_Icc_left (b0Vchart_neg ht).le
    refine ⟨hat.le.trans (hKChart.mapsTo (hZsub hz)).1,?_⟩
    exact hKChart.strictMonoOn.monotoneOn (hZsub hz) (hZsub hCutZ) hInvMono
  have hISub : MapsTo (fun z => (a,z)) I d.domain := by
    have hz := hT.mapsTo_inv (show VSharp ∈ Icc 0 (T V₀) from ⟨hPositive.le,hTopEq ▸ hSharpW⟩)
    have hBound := (hKChart.mapsTo ⟨(b0Vchart_neg ht).le.trans hz.1,hz.2⟩).2
    intro z hz
    exact hFull.symm ▸ ⟨le_rfl,hat.le,hz.1,hz.2.trans hBound⟩
  have hIlt : a < He VSharp := by
    have hz := hT.mapsTo_inv (show VSharp ∈ Icc 0 (T V₀) from ⟨hPositive.le,hTopEq ▸ hSharpW⟩)
    exact hat.trans_le (hKChart.mapsTo ⟨(b0Vchart_neg ht).le.trans hz.1,hz.2⟩).1
  have hRMono := (NonColl.incomingConeBondiJetIdentities hIlt d.solution.2.1 hISub
    (d.solution.2.2.2.1.of_le (by norm_num)) (d.solution.2.2.2.2.1.of_le (by norm_num))
    (fun _ hz => hRadius _ (hISub hz))).1
  have hTraceE (w : ℝ) (hw : w ∈ Icc 0 VSharp) : fE (rT (a,w)) = φT (a,w) := by
    have he := hRMono.injOn.leftInvOn_invFunOn (hIEnd w hw)
    change Function.invFunOn R I (R (He w)) = He w at he
    change d.scalar (a,Function.invFunOn R I (d.radius (a,Hf w))) = d.scalar (a,Hf w)
    rw [hExtId w hw, show d.radius (a,He w) = R (He w) from rfl,he]
  have hZeroT : T 0 = 0 := (hFTEq ⟨le_rfl,hV.1.le⟩).symm.trans hFZero
  have hInvE₀ : Function.invFunOn T (Icc 0 V₀) 0 = 0 := by
    have h : Function.invFunOn T (Icc 0 V₀) (T 0) = 0 :=
      hT.leftInvOn (show (0 : ℝ) ∈ Icc 0 V₀ from ⟨le_rfl,hV.1.le⟩)
    rwa [hZeroT] at h
  have hEndE : rT (a,VSharp) = R (He VSharp) :=
    congrArg (fun z => d.radius (a,z)) (hExtId VSharp ⟨hPositive.le,le_rfl⟩)
  have hStartE : rT (a,0) = R (K 0) := by
    change d.radius (a,Hf 0) = d.radius (a,K 0)
    rw [hExtId 0 ⟨le_rfl,hPositive.le⟩]
    exact congrArg (fun z => d.radius (a,K z)) hInvE₀
  have hIncomingE : ∀ ρ ∈ Icc (rT (a,0)) (rT (a,VSharp)), ∀ j ≤ 2,
      |iteratedDerivWithin j fE (Icc (rT (a,0)) (rT (a,VSharp))) ρ -
        iteratedDerivWithin j (RiiEps.backgroundConeData n a V₀ rb φb) (Icc 0 (rb (a,V₀))) ρ| ≤
        max CInS CInE * ε := by
    rw [hStartE,hEndE]
    intro ρ hρ j hj
    exact (hInE.2.2 ρ hρ j hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le)
  have hCenterR : rb (a,b0VGamma n a) = 0 :=
    (hCentre.1 (a,a) ⟨le_rfl,le_rfl,ha.2⟩).2.mpr rfl
  have hJoin := mainNoncollapsing_joinedIncomingComparison hn hΛ ha.2 hV.1 hBg
    hB0 hBgSlope hCenterR hJoinedSol hFNeg hPositive hJoinedSlice
    (fun _ hw => (hJoinedSlope _ (hJoinedSlice hw)).2) hLeftMargin hRightMargin
    hLL hFields.2.1 hFields.2.2 f₂ fE hTrace₂ hTraceE hIncoming₂ hIncomingE
  exact ⟨K, J, XL, d, hMax, hFull, hat, htv, hVε, hKV, hJ, hK, hKChart,
    hTerminal, hRadius, hT, hPositive, hWidth, hWide, hStripSol, hExteriorSol, hExteriorTrace, ⟨hS2M2,hS2M3⟩, ⟨hExteriorM2',hExteriorM3⟩, hJoin,
    φdata, hrIn, hRegular, hSharpMargin, hRealize, hExists, hEvery⟩

end CriticalCollapse.Cond
