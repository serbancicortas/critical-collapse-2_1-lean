module

public import CriticalCollapse.Proofs.RIBridge.Background
public import CriticalCollapse.Proofs.RIBridge.FrozenFields
public import CriticalCollapse.Proofs.FrontierSEG3.RegionI
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenBackground

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set MeasureTheory Elem B0 B0x287 NCData GammaCe DoubleNull Cond

/-- Graph node P:region-i-epsilon-proposition (L2501–2557).
All frozen estimates hold on one identified source, on the skeleton's parameter range
and in its uniform constant order. Equal-radius comparison uses the full paper domain. -/
theorem regionI_uniformFrozen (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∃ C_in > 0,
    ∀ V0 > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ Cbg > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let c := b0c n
      let Ω2 := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsSection3to5Background n c Λ uIn V0 Cbg Ω2 r φ Ωb rb φb →
      ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
        let uEps := Elem.uEps ε
        let cε := (1 - ε)*c
        let α := alphaC c
        let N : ℝ := n
        let D_bg := b0D uIn
        let RIε := regionIEpsSet c Λ uIn ε
        ∃ S : NonCollapsingSolutionData uEps (vCurveEps c Λ ε uEps) ε Λ,
          S.domain = Ri211.regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
          S.domainEps = regionIEps uIn uEps c Λ ε ∧
          S.OmegaSq = Ω2 ∧ S.radius = r ∧ S.phi = φ ∧
          HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
          HasCenterData RIε (phiCenterLog cε) S.OmegaEpsSq S.radiusEps S.phiEps ∧
          let Ω2ε := S.OmegaEpsSq
          let rε := S.radiusEps
          let φε := S.phiEps
          uIn < uEps ∧
          (∀ p ∈ RIε, 0 < partialV RIε rε p) ∧
          FrozenRegionIWeightedNull c Λ uIn ε C Ω2ε rε φε ∧
          (∀ p ∈ RIε,
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
            |bondiDr1 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr2 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr3 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-3 : ℝ)) ∧
            |γBarε p| ≤ C ∧
            |bondiDr1 RIε rε γBarε p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2)) ∧
            |bondiDr2 RIε rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr3 RIε rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr1 RIε rε φε p| ≤ C * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
            |bondiDr2 RIε rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
            |bondiDr3 RIε rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ)) ∧
            |partialU RIε φε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr1 RIε rε (partialU RIε φε) p| ≤
              C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (-(1 / 2) : ℝ)) ∧
            |bondiDr2 RIε rε (partialU RIε φε) p| ≤ C * |p.1 * p.2| ^ (-(3 / 2) : ℝ)) ∧
          (∀ v : ℝ, (uIn, v) ∈ RIε →
            |φε (uIn, v)| ≤ C_in ∧ |bondiDr1 RIε rε φε (uIn, v)| ≤ C_in ∧
            |bondiDr2 RIε rε φε (uIn, v)| ≤ C_in ∧ |bondiDr3 RIε rε φε (uIn, v)| ≤ C_in) ∧
          -- `C²_{u,v}` difference estimates (L.2517–2534)
          (∀ p ∈ RIε,
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
            let δφ : ℝ × ℝ → ℝ := fun q => φε q - (1 - ε) * φ q
            let δr : ℝ × ℝ → ℝ := fun q => rε q - r q
            let wL : ℝ := riDiffWeight n η p
            (∫ v' in p.1..p.2,
                (partialV RIε φε (p.1, v') - (1 - ε) * partialV D_bg φ (p.1, v')) ^ 2) +
              (∫ u' in p.1..min p.2 uEps,
                (partialU RIε φε (u', p.2) - (1 - ε) * partialU D_bg φ (u', p.2)) ^ 2) ≤
                C * (ε ^ 2 * r p * |p.1| ^ (2 - α + α * ((1 - c ^ 2) / c ^ 2) - η / (10 * N))) ∧
            |Real.log (γε p) -
                Real.log ((2 : ℝ) ^ (ε * (2 - ε)) * γ_bg p ^ ((1 - ε) ^ 2))| ≤
              C * (ε * |p.1| ^ (2 - α - η / (10 * N))) ∧
            |partialV RIε rε p - partialV D_bg r p| ≤
              C * (ε * r p ^ 2 * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |partialU RIε rε p - partialU D_bg r p| ≤
              C * (ε * wL * min (r p ^ 2 * |p.1 / p.2| ^ (c ^ 2)) (r p * |p.1|)) ∧
            |δr p| ≤ C * (ε * wL * min (r p ^ 3 * |p.1 / p.2| ^ (c ^ 2)) (r p ^ 2 * |p.1|)) ∧
            |partialV RIε (partialV RIε rε) p - partialV D_bg (partialV D_bg r) p| ≤
              C * (ε * wL * r p * |p.1 / p.2| ^ (c ^ 2 + 1)) ∧
            |partialU RIε (partialV RIε rε) p - partialU D_bg (partialV D_bg r) p| ≤
              C * (ε * wL * r p * |p.1 / p.2| ^ (c ^ 2)) ∧
            |partialU RIε (partialU RIε rε) p - partialU D_bg (partialU D_bg r) p| ≤
              C * (ε * wL * |p.1|) ∧
            |δφ p| ≤ C * (ε * wL * min (r p * |p.1| ^ (e1Exponent c))
              (min (r p ^ 3 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))
                (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 + (1 / 2 : ℝ))))) ∧
            |partialU RIε δφ p| ≤ C * (ε * wL * min (|p.1| ^ (e1Exponent c))
              (min (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))
                (r p * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 + (1 / 2 : ℝ))))) ∧
            |partialV RIε δφ p| ≤ C * (ε * wL *
              (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) * |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))) ∧
            |partialU RIε (partialV RIε δφ) p| ≤ C * (ε * wL *
              (r p * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) * |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))) ∧
            |partialV RIε (partialV RIε δφ) p| ≤ C * (ε * wL *
              (r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1))) ∧
            |partialU RIε (partialU RIε δφ) p| ≤
              C * (ε * |p.1| ^ (-2 : ℝ) * |p.1 / p.2| ^ ((1 / 2 : ℝ) + η / (10 * N))) ∧
            |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |partialV RIε γε p - partialV D_bg γ_bg p| ≤
              C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |partialV RIε (partialV RIε γε) p - partialV D_bg (partialV D_bg γ_bg) p| ≤
              C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N)))) ∧
          -- Bondi `C²` difference estimates (L.2538–2549)
          (∀ p ∈ RIε,
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
            let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
            let γBar_bg : ℝ × ℝ → ℝ := lapseGammaBar D_bg r
            |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr1 RIε rε γε p - bondiDr1 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 RIε rε γε p - bondiDr2 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |γBarε p - γBar_bg p| ≤ C * (ε * r p * |p.1| ^ (1 - η / (10 * N))) ∧
            |bondiDr1 RIε rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 RIε rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + 1 + η / (10 * N))) ∧
            |bondiDr1 RIε rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |bondiDr2 RIε rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
              C * (ε * r p * |p.2| ^ (-1 : ℝ) *
                |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |partialU RIε φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 + α / (2 * c ^ 2) - α - η / (10 * N))) ∧
            |bondiDr1 RIε rε (partialU RIε φε) p -
                (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)))) ∧
          -- `C_in RI difference` (L.2554): equal-radius `C²` convergence on `C_in^+ ∩ ℛ^I_ε`
          (∀ v : ℝ, (uIn, v) ∈ RIε → ∃ v' : ℝ, (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) ∧
          (∀ v v' : ℝ, (uIn, v) ∈ RIε → (uIn, v') ∈ D_bg → rε (uIn, v) = r (uIn, v') →
            |φε (uIn, v) - φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr1 RIε rε φε (uIn, v) - bondiDr1 D_bg r φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr2 RIε rε φε (uIn, v) - bondiDr2 D_bg r φ (uIn, v')| ≤ C_in * ε) := by
  let c := b0c n
  have hcn := b0c_sq_eq n hn
  obtain ⟨A, hA, UB, hUB, VB, hVB, bg⟩ := frozenRegionI_background_exists n hn Λ hΛ
  obtain ⟨ηF, hηF, HF⟩ := FrontierSEG3.regionIEpsilonProposition_proof
    n hn c (b0Par_c_pos n hn) hcn Λ hΛ A hA
  obtain ⟨UD, hUD, dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UP, hUP, eP, heP, hcap, pack⟩ := regionI_packageFrozen n hn Λ hΛ
  refine ⟨ηF/2, half_pos hηF, ?_⟩
  intro η hη
  obtain ⟨UF, VF, C, hUF, hVF, hC, HFη⟩ := HF η ⟨hη.1, hη.2.trans_lt (half_lt_self hηF)⟩
  let U := min UB (min UD (min UP UF))
  refine ⟨U, lt_min hUB (lt_min hUD (lt_min hUP hUF)), C, hC, ?_⟩
  intro uIn hu
  have within {X : ℝ} (hX : U ≤ X) : uIn ∈ Ico (-X) 0 := ⟨(neg_le_neg hX).trans hu.1, hu.2⟩
  let V := min VB VF
  have hV : 0 < V := lt_min hVB hVF
  obtain ⟨O, R, F, OV, RV, FV, refBg⟩ :=
    bg uIn (within (min_le_left _ _)) V ⟨hV, min_le_left _ _⟩
  obtain ⟨eF, CI, heF, hCI, atRef⟩ :=
    HFη uIn (within (by simp [U, min_le_iff])) V ⟨hV, min_le_right _ _⟩ O R F OV RV FV refBg
  refine ⟨CI, hCI, ?_⟩
  intro V0 hV0
  refine ⟨min eP eF, lt_min heP heF, (min_le_left _ _).trans hcap, ?_⟩
  intro Cbg hCbg Ωb rb φb _ Ω r φ hBg ε hε t ce α N E D
  have hE : regionI c Λ uIn ∪ regionII c Λ uIn = E :=
    dom c hcn uIn (within (by simp [U, min_le_iff]))
  obtain ⟨hO, hR, hF⟩ := regionI_backgroundAgreement hΛ hE refBg hBg
  change EqOn O Ω E at hO
  change EqOn R r E at hR
  change EqOn F φ E at hF
  have heF' : ε ∈ Ioo 0 eF :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨Oe, re, fe, ht, sol, center, trace, slope, W, B, I, Q, J, range, conv⟩ := atRef ε heF'
  have sub : D ⊆ E := hE ▸ frozenRegionIEps_subset_background hΛ hε.1
  have newTrace v (hv : (t,v) ∈ D) : re (t,v) = r (t,v) ∧ fe (t,v) = (1-ε)*φ (t,v) := by
    obtain ⟨hr, hf⟩ := trace v hv
    exact ⟨hr.trans (hR (sub hv)), hf.trans (congrArg ((1-ε)*·) (hF (sub hv)))⟩
  have heP' : ε ∈ Ioo 0 (min eP (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  obtain ⟨S, hSD, hSED, so, sr, sf, oe, er, ef, hCs, _⟩ :=
    pack uIn (within (by simp [U, min_le_iff])) V0 hV0 Cbg hCbg Ωb rb φb hBg ε heP'
      Oe re fe sol center newTrace
  refine ⟨S, hSD, hSED, so, sr, sf, hCs, ?_⟩
  simp only [oe, er, ef]
  have dU {D' : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D') :
      EqOn (partialU D' f) (partialU D' g) D' := fun _ hp => partialU_congr h hp
  have dV {D' : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D') :
      EqOn (partialV D' f) (partialV D' g) D' := fun _ hp => partialV_congr h hp
  have radial {f g : ℝ × ℝ → ℝ} (h : EqOn f g E) :
      EqOn (bondiDr1 E R f) (bondiDr1 E r g) E :=
    fun _ hp => congrArg₂ (· / ·) (dV h hp) (dV hR hp)
  have gamma : EqOn (lapseGamma E O R) (lapseGamma E Ω r) E :=
    fun _ hp => congrArg₂ (· / ·) (hO hp) (dV hR hp)
  have bar : EqOn (lapseGammaBar E R) (lapseGammaBar E r) E :=
    fun _ hp => congrArg ((-2 : ℝ) * ·) (dU hR hp)
  have dF : EqOn (fun q => fe q - (1-ε)*F q) (fun q => fe q - (1-ε)*φ q) D :=
    fun p hp => congrArg (fun x => fe p - (1-ε)*x) (hF (sub hp))
  rw [hE] at Q J range conv
  simp only [show regionIEpsSet c Λ uIn ε = D from rfl, show uEpsVal ε = t from rfl] at Q J
  refine ⟨center, ht, slope, W, B, I, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpE := sub hp
    have intV :
        (∫ v in p.1..p.2, (partialV D fe (p.1,v) - (1-ε)*partialV E F (p.1,v))^2) =
        ∫ v in p.1..p.2, (partialV D fe (p.1,v) - (1-ε)*partialV E φ (p.1,v))^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.2.2.1]
      intro v hv
      exact congrArg (fun x => (partialV D fe (p.1,v) - (1-ε)*x)^2)
        (dV hF (show (p.1,v) ∈ E from ⟨hpE.1, hv.1, hv.2.trans_lt hpE.2.2⟩))
    have intU :
        (∫ u in p.1..min p.2 t, (partialU D fe (u,p.2) - (1-ε)*partialU E F (u,p.2))^2) =
        ∫ u in p.1..min p.2 t, (partialU D fe (u,p.2) - (1-ε)*partialU E φ (u,p.2))^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (show p.1 ≤ min p.2 t from le_min hp.2.2.1 hp.2.1)]
      intro u hu
      exact congrArg (fun x => (partialU D fe (u,p.2) - (1-ε)*x)^2)
        (dU hF (show (u,p.2) ∈ E from ⟨hpE.1.trans hu.1, hu.2.trans (min_le_left _ _), hpE.2.2⟩))
    simpa only [intV, intU, hR hpE, hF hpE, dV hR hpE, dU hR hpE, dV (dV hR) hpE,
      dU (dV hR) hpE, dU (dU hR) hpE, dU dF hp, dV dF hp, dU (dV dF) hp,
      dV (dV dF) hp, dU (dU dF) hp, gamma hpE, dV gamma hpE, dV (dV gamma) hpE]
      using Q p hp
  · intro p hp
    have q := sub hp
    simpa only [gamma q, bar q, hR q, radial gamma q, radial (radial gamma) q,
      radial bar q, radial (radial bar) q, radial hF q, radial (radial hF) q,
      dU hF q, radial (dU hF) q, bondiDr2] using J p hp
  · intro v hv
    obtain ⟨w, hw, hw'⟩ := range v hv
    exact ⟨w, hw, hw'.trans (hR hw)⟩
  · intro v w hv hw heq
    simpa only [hF hw, radial hF hw, radial (radial hF) hw, bondiDr2] using
      conv v w hv hw (heq.trans (hR hw).symm)

end CriticalCollapse.RIBridge
