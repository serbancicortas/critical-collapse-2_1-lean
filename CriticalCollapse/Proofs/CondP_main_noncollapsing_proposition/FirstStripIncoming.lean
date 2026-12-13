module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripMatching
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.ExteriorBackground
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.IncomingProfiles
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionalJets
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem Geom LocRi191 NCData RrChainC Rrx294
open scoped Classical

set_option autoImplicit false

/-- On a full-width development with the prescribed lower terminal
trace, the first-strip interface supplies its M3 rows and the three M4
estimates for existing equal-radius partners on the paper cone. -/
theorem mainNoncollapsing_firstStripIncoming
    (hFirst : Skel.P_region_ii_epsilon_part_1_proposition)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let c := b0c n
    ∃ η₀ : ℝ, η₀ > 0 ∧ ∀ η ∈ Ioo 0 η₀, ∀ Cbg > (0 : ℝ),
    ∃ U > 0, ∃ VStar > 0, ∃ Cdiff > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 VStar,
    ∀ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
    IsSection3to5Background n c Λ a V₀ Cbg Ω r φ ΩV rV φV →
    ∃ ε₀ > 0, ∃ CIn > 0, ∀ ε ∈ Ioo 0 ε₀,
    let t := uEps ε
    let v := epsilonSeam c Λ ε
    let centre := phiCenterLog (cEps c ε)
    let S := firstStrip c Λ a ε
    let D := kM a t v
    let Db := CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a
    ∀ X ≥ v, ∀ ΩD rD φD : ℝ × ℝ → ℝ,
    ∀ dev : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine centre ΩD rD φD,
    dev.domain = kM a t X →
    (∀ w ∈ Icc t v, dev.radius (t,w) = r (t,w) ∧ dev.scalar (t,w) = (1-ε) * φ (t,w)) →
    (∀ p ∈ D, 0 < partialV D dev.radius p) →
    let α := alphaC c
    (∀ p ∈ S,
            let V := coordV n p.2
            let γε := lapseGamma D dev.lapse dev.radius
            let γ_bg := lapseGamma Db Ω r
            let γBarε := lapseGammaBar D dev.radius
            let γBar_bg := lapseGammaBar Db r
            |γε p - γ_bg p| ≤ Cdiff * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D dev.radius γε p - bondiDr1 Db r γ_bg p| ≤
              Cdiff * (ε * |p.1| ^ (-3 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D dev.radius γε p - bondiDr2 Db r γ_bg p| ≤
              Cdiff * (ε * |p.1| ^ (-4 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |γBarε p - γBar_bg p| ≤ Cdiff * (ε * |p.1| ^ (2 - η)) ∧
            |bondiDr1 D dev.radius γBarε p - bondiDr1 Db r γBar_bg p| ≤
              Cdiff * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D dev.radius γBarε p - bondiDr2 Db r γBar_bg p| ≤
              Cdiff * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D dev.radius dev.scalar p - (1 - ε) * bondiDr1 Db r φ p| ≤
              Cdiff * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D dev.radius dev.scalar p - (1 - ε) * bondiDr2 Db r φ p| ≤
              Cdiff * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |partialU D dev.scalar p - (1 - ε) * partialU Db φ p| ≤
              Cdiff * (ε * |p.1| ^ (1 - α - η)) ∧
            |bondiDr1 D dev.radius (partialU D dev.scalar) p -
                (1 - ε) * bondiDr1 Db r (partialU Db φ) p| ≤
              Cdiff * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ))) ∧
    ∀ w w', (a,w) ∈ S → (a,w') ∈ Db → dev.radius (a,w) = r (a,w') →
      |dev.scalar (a,w) - φ (a,w')| ≤ CIn * ε ∧
      |bondiDr1 D dev.radius dev.scalar (a,w) - bondiDr1 Db r φ (a,w')| ≤ CIn * ε ∧
      |bondiDr2 D dev.radius dev.scalar (a,w) - bondiDr2 Db r φ (a,w')| ≤ CIn * ε := by
  intro c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η₀,hη₀,_,hApply⟩ :=
    hFirst n hn c (b0Par_c_pos n hn) (b0c_sq_eq n hn) Λ hΛ
  obtain ⟨UB,hUB,hBackground⟩ := mainNoncollapsing_fullBackground n hn Λ hΛ
  obtain ⟨UD,hUD,hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  refine ⟨η₀,hη₀,?_⟩
  intro η hη Cbg hCbg
  obtain ⟨Cdiff,hCdiff,US,hUS,VStar,hVStar,_,_,_,hS⟩ := hApply η ⟨hη.1,hη.2.le⟩ Cbg hCbg
  let U := min US (min UB (min UD (1 / 2)))
  refine ⟨U,lt_min hUS (lt_min hUB (lt_min hUD (by norm_num))),VStar,hVStar,Cdiff,hCdiff,?_⟩
  intro a ha V₀ hV₀ Ω r φ ΩV rV φV hBg
  have hSmall {y : ℝ} (hy : U ≤ y) : a ∈ Ico (-y) 0 :=
    ⟨(neg_le_neg hy).trans ha.1,ha.2⟩
  have haS := hSmall (min_le_left _ _)
  have haB := hSmall ((min_le_right _ _).trans (min_le_left _ _))
  have haD := hSmall ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haHalf := hSmall ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ha₁ : -1 < a := by linarith only [haHalf.1]
  have hDom : CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a = b0D a := hDomain c (b0c_sq_eq n hn) a haD
  obtain ⟨hFull,hFields,hPaperFields⟩ := hBackground a haB V₀ hV₀.1 Cbg Ω r φ ΩV rV φV hBg
  have hPaper : IsDoubleNullSolution 3 Λ (b0D a) Ω r φ := hDom ▸ hBg.1 3 (by norm_num)
  have hPaperSlope : ∀ p ∈ b0D a, 0 < partialV (b0D a) r p := hDom ▸ hBg.2.2.2.2.2.1
  have hFullBg := mainNoncollapsing_fullBackgroundPredicate hΛ hBg hDom hFields hPaperFields
  have hBgSlope := hFullBg.2.2.2.2.2.1
  rw [hDom] at hBgSlope
  have hFullSlope := mainNoncollapsing_fullBackgroundSlope hn ha.2 hV₀.1 hFullBg hFull hBgSlope
  obtain ⟨_,_,hS'⟩ := hS a haS
  obtain ⟨e₀,he₀,heA,CIn,hCIn,hBuild⟩ := hS' V₀ hV₀ Ω r φ ΩV rV φV hBg
  refine ⟨e₀,he₀,CIn,hCIn,?_⟩
  intro ε hε t v centre S D Db X hX ΩD rD φD d hd hTrace hSlope α
  change Db = b0D a at hDom
  obtain ⟨hcε,_,_,_,_,_,_,_,_,e,_,_,_,_,_,hED,hES,_,_,_,_,_,_,_,_,source,z,hz,
    hSrcD,hSrcE,_,hSrcR,hSrcP,_,hER,hEP,hTail⟩ := hBuild ε hε
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hDiff,hCompare⟩ := hTail
  have ht := uEps_neg hε.1
  have hat := ((bn01_between_iff ha.2 ha₁ hε.1).mpr
    (hε.2.trans_le (heA.trans (min_le_right _ _)))).1
  have htv : t < v := source.hab
  have hce : cEps c ε ≠ 0 := (half_pos (b0Par_c_pos n hn) |>.trans_le hcε.1).ne'
  have hdc : D ⊆ d.domain := by
    rw [hd]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX⟩
  obtain ⟨hEDom,hΩ,hr,hφ⟩ := mainNoncollapsing_firstStripMatching_of_source hΛ hat htv hX
    d e hdc hED source (hSrcE.symm ▸ hER) (hSrcE.symm ▸ hEP)
    (hSrcD.symm ▸ hSrcR) (hSrcD.symm ▸ hSrcP) hTrace
  have hSol : IsDoubleNullSolution 3 Λ D d.lapse d.radius d.scalar :=
    Model2.isDoubleNullSolution_mono d.solution hdc (gtContU_uniqueDiff_kM hat htv)
  have hL : vCurveEps c Λ ε a < v :=
    (rr64bW_curveStrictMono hΛ hce) ha.2.le ht.le hat
  have hv : v < 0 := vCurveEps_neg c Λ ε t hΛ hce ht
  have hSa : BondiConv2.fixedUSlice S a = Icc (vCurveEps c Λ ε a) v := by
    ext w
    exact ⟨fun hw => ⟨hw.1.2.2.1,hw.2⟩,
      fun hw => ⟨⟨le_rfl,hat.le,hw.1,hw.2.trans hv.le⟩,hw.2⟩⟩
  have hSD : S ⊆ D := fun _ hp => e.sub (hES hp)
  let rb := fun p : ℝ × ℝ => if p.2 < 0 then r (p.1,-|p.2| ^ (2 * (n : ℝ))) else rV p
  let φb := fun p : ℝ × ℝ => if p.2 < 0 then φ (p.1,-|p.2| ^ (2 * (n : ℝ))) else φV p
  have hCentreMem : (a,a) ∈ Db := hDom.symm ▸ (show (a,a) ∈ b0D a from ⟨le_rfl,le_rfl,ha.2⟩)
  have hCenterPaper := hBg.2.1.1 (a,a) hCentreMem
  have hCenterR : rb (a,b0VGamma n a) = 0 :=
    (hPaperFields.2.1 (show (a,a) ∈ b0D a from ⟨le_rfl,le_rfl,ha.2⟩)).trans (hCenterPaper.2.mpr rfl)
  have hBgJets := mainNoncollapsing_paperProfileJets (by omega : 1 ≤ n) ha.2 hV₀.1 hFull
    hFullSlope hCenterR hPaper hPaperSlope hPaperFields.2.1 hPaperFields.2.2
  have hOld := (b0Vchart_neg (n := n) ha.2).trans hV₀.1
  have hFullSlice : MapsTo (fun V => (a,V)) (Icc (b0VGamma n a) V₀) (b0P n a V₀) :=
    fun _ hV => ⟨le_rfl,ha.2,hV.1,hV.2⟩
  obtain ⟨_,hBij,_,_⟩ := NonColl.incomingConeBondiJetIdentities hOld hFull.2.1 hFullSlice
    (hFull.2.2.2.1.of_le (by norm_num)) (hFull.2.2.2.2.1.of_le (by norm_num))
    (fun _ hV => hFullSlope _ (hFullSlice hV))
  have hBij' : BijOn (fun V => rb (a,V)) (Icc (b0VGamma n a) V₀) (Icc 0 (rb (a,V₀))) := by
    rw [← hCenterR]
    exact hBij
  let P := regionIIV n c Λ a ∪ {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
  have hBgEq := mainNoncollapsing_firstStripBackgroundProfile (P := P) (rb := rb) (φb := φb)
    (by omega : 1 ≤ n) ha.2 (fun V hV => Or.inr ⟨le_rfl,ha.2,hV.1,hV.2⟩)
    hFields.2.1 hFields.2.2 hPaperFields.2.1 hPaperFields.2.2 hBij'
  have hTopEq : rb (a,V₀) = rV (a,V₀) :=
    hFields.2.1 (Or.inr ⟨le_rfl,ha.2,hV₀.1.le,le_rfl⟩)
  constructor
  · have hJets := mainNoncollapsing_regionalBondiRestriction
      (Subset.rfl : D ⊆ D) hSol.2.1 hSol hSlope hΩ.symm hr.symm hφ.symm
    rw [hEDom] at hDiff
    intro p hp
    let γe := lapseGamma D d.lapse d.radius
    let γBg := lapseGamma Db Ω r
    let ge := lapseGammaBar D d.radius
    let gBg := lapseGammaBar Db r
    let er := ε * |coordV n p.2| * |p.1| ^ (-10 : ℝ)
    have hpD := hSD hp
    obtain ⟨hGa,hGbar,hGbarJ,hScalarJ,hU,hUJ⟩ := hDiff p hp
    have hGamma (j : ℕ) (hj : j ≤ 2) :
        |((BdBondi.radial D d.radius)^[j] γe) p - ((BdBondi.radial Db r)^[j] γBg) p| ≤
          Cdiff * (ε * |p.1| ^ (-2 - (j : ℝ) - η) + er) := by
      have h := hGa j hj
      rw [(hJets.1 j (by omega)).1 hpD] at h
      exact h
    have hBar (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2) :
        |((BdBondi.radial D d.radius)^[j] ge) p - ((BdBondi.radial Db r)^[j] gBg) p| ≤
          Cdiff * (ε * |p.1| ^ (-(j : ℝ) - η) + er) := by
      have h := hGbarJ j hj hj'
      rw [(hJets.1 j (by omega)).2.1 hpD] at h
      exact h
    have hScalar (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2) :
        |((BdBondi.radial D d.radius)^[j] d.scalar) p -
          (1-ε) * ((BdBondi.radial Db r)^[j] φ) p| ≤ Cdiff * (ε * |p.1| ^ (-(j : ℝ) - η) + er) := by
      have h := hScalarJ j hj hj'
      rw [(hJets.1 j (by omega)).2.2 hpD] at h
      exact h
    have e1 {A : Set (ℝ × ℝ)} {R F : ℝ × ℝ → ℝ} : ((BdBondi.radial A R)^[1]) F = bondiDr1 A R F := rfl
    have e2 {A : Set (ℝ × ℝ)} {R F : ℝ × ℝ → ℝ} : ((BdBondi.radial A R)^[2]) F = bondiDr2 A R F := rfl
    have hg₁ := hGamma 1 (by decide)
    have hg₂ := hGamma 2 (by decide)
    norm_num only [e1,e2,Nat.cast_one,Nat.cast_ofNat,
      show (-2 : ℝ) - 1 = -3 by norm_num,show (-2 : ℝ) - 2 = -4 by norm_num] at hg₁ hg₂
    refine ⟨?_,hg₁,hg₂,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [Function.iterate_zero_apply,Nat.cast_zero,sub_zero] using hGamma 0 (by decide)
    · have he := (hJets.1 0 (by decide)).2.1 hpD
      simp only [Function.iterate_zero_apply] at he
      rw [he] at hGbar
      have eT : Gt36.bondiGammabar D d.radius = lapseGammaBar D d.radius := rfl
      have eBg : Gt36.bondiGammabar (CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a) r =
        lapseGammaBar Db r := rfl
      simpa only [eT,eBg,mul_assoc] using hGbar
    · simpa only [e1,Nat.cast_one] using hBar 1 (by decide) (by decide)
    · simpa only [e2,Nat.cast_ofNat] using hBar 2 (by decide) (by decide)
    · simpa only [e1,Nat.cast_one] using hScalar 1 (by decide) (by decide)
    · simpa only [e2,Nat.cast_ofNat] using hScalar 2 (by decide) (by decide)
    · have he := hJets.2 0 (by decide) hpD
      simp only [Function.iterate_zero_apply] at he
      rw [he] at hU
      simpa only [mul_assoc] using hU
    · have he := hJets.2 1 (by decide) hpD
      simp only [Function.iterate_one] at he
      rw [he] at hUJ
      exact hUJ
  · intro w w' hw hw' he
    have hw'' : w' ∈ Ico a 0 := (show (a,w') ∈ b0D a from hDom ▸ hw').2
    have hwS : w ∈ Icc (vCurveEps c Λ ε a) v :=
      ⟨hw.1.2.2.1,hw.2⟩
    rw [hDom]
    exact mainNoncollapsing_firstStripIncomingOfProfile hL hSol hSa hSD hSlope
      (fun _ hp => (hr (hSD hp)).symm) (fun _ hp => (hφ (hSD hp)).symm) hBgJets
      (fun ρ hρ j hj => by
        have h := hCompare.2 ρ hρ j hj
        have hMem : ρ ∈ Icc 0 (rb (a,V₀)) := hTopEq.symm ▸ hCompare.1 hρ
        rw [← hTopEq] at h
        have hJet := iteratedDerivWithin_congr (n := j) hBgEq hMem
        dsimp only [P] at hJet
        dsimp only [Function.comp_apply] at h
        rw [← hJet]
        convert h using 6 <;> split <;> rfl) w w' hwS hw'' he

end CriticalCollapse.Cond
