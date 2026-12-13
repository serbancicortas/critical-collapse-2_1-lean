module

public import CriticalCollapse.Proofs.RrChainB.FirstStripFibreEnergy
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedPartials
public import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set MeasureTheory DoubleNull EpsChainB Prio12 RrChainD

/-- RR-64-B1 (B1-A1 and B1-A2), RR-64-B §3.5. On the actual
closed real-power strip, the outgoing flux and weighted bulk energy
increase by at most two under the correction. The incoming energy
is unchanged because its derivative and time limits are invariant. -/
theorem rr64B1_correctedEnergiesOnPowerStrip {uIn uE K β a s t : ℝ}
    (hu : uIn < uE) (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hst : s < t) {H : ℝ → ℝ} (hH : ContDiffOn ℝ 1 H (Icc s t))
    (hSmall : ∀ V ∈ Icc s t, |H V| ≤ Real.log 2) :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let E := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uE ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ VC uE}
    let χ := renormalizedV H t
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    let Ehat := F '' E
    let w := fun q : ℝ × ℝ => (q.1,Function.invFunOn χ (Icc s t) q.2)
    MapsTo Prod.snd E (Icc s t) →
    ∀ ψ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ E →
    ∀ p ∈ E,
      let Q := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ z.2 ∈ Icc (VC z.1) p.2}
      let Qhat := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ z.2 ∈ Icc (χ (VC z.1)) (χ p.2)}
      let f := partialU E ψ
      let g := partialV E ψ
      let fhat := partialU Ehat (ψ ∘ w)
      let ghat := partialV Ehat (ψ ∘ w)
      ((∫ V in χ (VC p.1)..χ p.2, (ghat (p.1,V))^2) +
        ∫ z in Qhat, |z.1|⁻¹*(ghat z)^2 ∂(volume.prod volume)) ≤
        2*((∫ V in VC p.1..p.2, (g (p.1,V))^2) +
          ∫ z in Q, |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ∧
      (∫ u in p.1..uC p.2, |u|^a*(fhat (u,χ p.2))^2) =
        ∫ u in p.1..uC p.2, |u|^a*(f (u,p.2))^2 := by
  intro VC uC E χ F Ehat w hJ ψ hψ p hp Q Qhat f g fhat ghat
  obtain ⟨_,_,hE,_⟩ := realFirstStrip_calculus hu huE hK hβ hβ1
  obtain ⟨v,⟨hv,hv'⟩,_⟩ := realFirstStrip_matchingPoint huE hK hβ hp
  have hvID : uC p.2 = v := strip2B_realFirstStripMatchingTime hK hβ (hv.2.trans_lt huE) hv'
  obtain ⟨hv₀,hHorizontal⟩ := realFirstStrip_horizontal huE hK hβ hp hv hv'
  have hOrdered : p.1 ≤ uC p.2 := hvID.symm ▸ hv.1
  have hHor (u' : ℝ) (hu' : u' ∈ Icc p.1 (uC p.2)) : (u',p.2) ∈ E :=
    hHorizontal u' (hvID ▸ hu')
  have hVert (u' : ℝ) (hu' : u' ∈ Icc p.1 (uC p.2)) (V : ℝ) (hV : V ∈ Icc (VC u') p.2) :
      (u',V) ∈ E := by
    have hq := hHor u' hu'
    exact ⟨hq.1,hq.2.1,hV.1,hV.2.trans hq.2.2.2⟩
  have hVC (u' : ℝ) (hu' : u' ∈ Icc p.1 (uC p.2)) : VC u' ∈ Icc s t :=
    hJ (hVert u' hu' _ ⟨le_rfl,(hHor u' hu').2.2.1⟩)
  have hpJ : p.2 ∈ Icc s t := hJ hp
  have hVCp := hVC p.1 ⟨le_rfl,hOrdered⟩
  have hVCcont : Continuous VC :=
    (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hβ.le))).neg
  have hχcont : ContinuousOn χ (Icc s t) :=
    fun W hW => (rrF1ChDef_hasDerivWithinAt hH.continuousOn hW).continuousWithinAt
  have hχ := (rrF1ChDef_diffeomorphism hst 1 hH).strictMonoOn
  obtain ⟨hEhat,_,_,hPart⟩ := rr64b1_correctedPartials hst hH hE hJ
  have hFirst := (hPart ψ (hψ.of_le (by norm_num))).1
  have hG : ContinuousOn g E := (contDiffOn_partialV (n := 1) hψ hE).continuousOn
  have hComp : ContDiffOn ℝ 1 (ψ ∘ w) Ehat := by
    have hDiffeo := rrF1ChDef_diffeomorphism hst 1 hH
    have hinv : MapsTo w Ehat E := (rr64b1_correctedPartials hst hH hE hJ).2.1 |> fun hh q hq => (hh q hq).1
    have hDomain : MapsTo Prod.snd Ehat (Icc (χ s) t) := by
      rintro q ⟨x,hx,rfl⟩
      exact hDiffeo.mapsTo (hJ hx)
    have hw : ContDiffOn ℝ 1 w Ehat :=
      contDiffOn_fst.prodMk ((hDiffeo.contDiffOn_inv.of_le (by norm_num)).comp contDiffOn_snd hDomain)
    exact (hψ.of_le (by norm_num)).comp hw hinv
  have hGhat : ContinuousOn ghat Ehat := (contDiffOn_partialV (n := 0) hComp hEhat).continuousOn
  have hMaps (u' : ℝ) (hu' : u' ∈ Icc p.1 (uC p.2)) :
      MapsTo (fun V => (u',V)) (Icc (VC u') p.2) E := hVert u' hu'
  have hMapsHat (u' : ℝ) (hu' : u' ∈ Icc p.1 (uC p.2)) :
      MapsTo (fun V => (u',V)) (χ '' Icc (VC u') p.2) Ehat := by
    rintro V ⟨W,hW,rfl⟩
    exact ⟨(u',W),hMaps u' hu' hW,rfl⟩
  have hFibre (u' : ℝ) (hu' : u' ∈ Icc p.1 (uC p.2)) :
      ContinuousOn (fun V => g (u',V)) (Icc (VC u') p.2) ∧
      ContinuousOn (fun V => ghat (u',V)) (χ '' Icc (VC u') p.2) ∧
      ∀ V ∈ Icc (VC u') p.2, ghat (u',χ V) = Real.exp (-H V)*g (u',V) :=
    ⟨hG.comp (continuous_const.prodMk continuous_id).continuousOn (hMaps u' hu'),
      hGhat.comp (continuous_const.prodMk continuous_id).continuousOn (hMapsHat u' hu'),
      fun V hV => (hFirst _ (hMaps u' hu' hV)).2⟩
  have hFlux := hFibre p.1 ⟨le_rfl,hOrdered⟩
  have hOut := (rr64B1_fibreEnergy hVCp hpJ hp.2.2.1 hH.continuousOn hSmall
    hFlux.1 hFlux.2.1 hFlux.2.2).2
  have hQsub : Q ⊆ E := fun z hz => hVert z.1 hz.1 z.2 hz.2
  have hQclosed : IsClosed Q :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hVCcont.comp continuous_fst) continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have hQC := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hQclosed
    (show Q ⊆ Icc uIn uE ×ˢ Icc s t from fun z hz =>
      ⟨⟨(hQsub hz).1,(hQsub hz).2.1⟩,hJ (hQsub hz)⟩)
  have hχImage (u' : ℝ) (hu' : u' ∈ Icc p.1 (uC p.2)) :
      χ '' Icc (VC u') p.2 = Icc (χ (VC u')) (χ p.2) :=
    ContinuousOn.image_Icc_of_monotoneOn ((hHor u' hu').2.2.1)
      (hχcont.mono (Icc_subset_Icc (hVC u' hu').1 hpJ.2))
      (hχ.monotoneOn.mono (Icc_subset_Icc (hVC u' hu').1 hpJ.2))
  have hQeq : F '' Q = Qhat := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq.1,(hχImage q.1 hq.1) ▸ mem_image_of_mem χ hq.2⟩
    · intro hz
      have hv : z.2 ∈ χ '' Icc (VC z.1) p.2 := (hχImage z.1 hz.1).symm ▸ hz.2
      obtain ⟨V,hV,hEq⟩ := hv
      exact ⟨(z.1,V),⟨hz.1,hV⟩,Prod.ext rfl hEq⟩
  have hQhatSub : Qhat ⊆ Ehat := by rw [← hQeq]; exact image_mono hQsub
  have hQhatC : IsCompact Qhat := by
    rw [← hQeq]
    exact hQC.image_of_continuousOn (continuousOn_fst.prodMk (hχcont.comp continuousOn_snd (hJ.mono hQsub subset_rfl)))
  have huNeg (u' : ℝ) (hu' : u' ∈ Icc p.1 (uC p.2)) : u' < 0 :=
    (hHor u' hu').2.1.trans_lt huE
  have hWeight {Q' : Set (ℝ × ℝ)} (hsub : ∀ z ∈ Q', z.1 ∈ Icc p.1 (uC p.2)) :
      ContinuousOn (fun z : ℝ × ℝ => |z.1|⁻¹) Q' :=
    continuous_fst.abs.continuousOn.inv₀ (fun z hz => abs_ne_zero.mpr (huNeg z.1 (hsub z hz)).ne)
  have hIQ : IntegrableOn (fun z => |z.1|⁻¹*(g z)^2) Q (volume.prod volume) := ((hWeight (Q' := Q) (fun z hz => hz.1)).mul
    ((hG.mono hQsub).pow 2)).integrableOn_compact hQC
  have hIQhat : IntegrableOn (fun z => |z.1|⁻¹*(ghat z)^2) Qhat (volume.prod volume) := ((hWeight (Q' := Qhat) (fun z hz => hz.1)).mul
    ((hGhat.mono hQhatSub).pow 2)).integrableOn_compact hQhatC
  let base := fun u' : ℝ => max s (min t (VC u'))
  have hBase : Continuous base := continuous_const.max (continuous_const.min hVCcont)
  have hBaseRange : MapsTo base univ (Icc s t) := fun x _ =>
    ⟨le_max_left _ _,max_le hst.le (min_le_left _ _)⟩
  have hχBase : Measurable (χ ∘ base) :=
    (continuousOn_univ.mp (hχcont.comp hBase.continuousOn hBaseRange)).measurable
  have hBaseEq (u' : ℝ) (hu' : u' ∈ Icc p.1 (uC p.2)) : base u' = VC u' := by
    dsimp only [base]
    rw [min_eq_right (hVC u' hu').2,max_eq_right (hVC u' hu').1]
  have hQBase : {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ z.2 ∈ Icc (base z.1) p.2} = Q := by
    ext z
    constructor <;> rintro ⟨hz,hR⟩ <;> refine ⟨hz,?_⟩
    · rw [hBaseEq z.1 hz] at hR
      exact hR
    · rw [hBaseEq z.1 hz]
      exact hR
  have hQhatBase : {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧
      z.2 ∈ Icc (χ (base z.1)) (χ p.2)} = Qhat := by
    ext z
    constructor <;> rintro ⟨hz,hR⟩ <;> refine ⟨hz,?_⟩
    · rw [hBaseEq z.1 hz] at hR
      exact hR
    · rw [hBaseEq z.1 hz]
      exact hR
  have hBulk := rr64B1_fibreBulkTransfer (base := base) (w := fun u' => |u'|⁻¹)
    (g := g) (ĝ := ghat) hOrdered hpJ hst hBase.measurable hH.continuousOn hSmall hχBase
    (fun x hx => by rw [hBaseEq x hx]; exact ⟨hVC x hx,(hHor x hx).2.2.1,by positivity⟩)
    (fun x hx => by rw [hBaseEq x hx]; exact hFibre x hx)
  have hBulk' := hBulk (hQBase.symm ▸ hIQ) (hQhatBase.symm ▸ hIQhat)
  rw [hQBase,hQhatBase] at hBulk'
  refine ⟨by linarith only [hOut,hBulk'],?_⟩
  apply intervalIntegral.integral_congr
  intro u' hu'
  rw [uIcc_of_le hOrdered] at hu'
  have hEq := (hFirst (u',p.2) (hHor u' hu')).1
  change fhat (u',χ p.2) = f (u',p.2) at hEq
  change |u'|^a*(fhat (u',χ p.2))^2 = |u'|^a*(f (u',p.2))^2
  rw [hEq]

/-- RR-64-B1 (B1-A1 and B1-A2). The corrected energy comparison
on a domain identified with the closed real-power strip. -/
theorem rr64B1_correctedEnergiesOfDomain {uIn uE K β a s t : ℝ}
    {E : Set (ℝ × ℝ)}
    (hE : E = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uE ∧ -(K*|p.1|^β) ≤ p.2 ∧ p.2 ≤ -(K*|uE|^β)})
    (hu : uIn < uE) (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hst : s < t) {H : ℝ → ℝ} (hH : ContDiffOn ℝ 1 H (Icc s t))
    (hSmall : ∀ V ∈ Icc s t, |H V| ≤ Real.log 2) :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let χ := renormalizedV H t
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    let Ehat := F '' E
    let w := fun q : ℝ × ℝ => (q.1,Function.invFunOn χ (Icc s t) q.2)
    MapsTo Prod.snd E (Icc s t) →
    ∀ ψ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ E →
    ∀ p ∈ E,
      let Q := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ z.2 ∈ Icc (VC z.1) p.2}
      let Qhat := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ z.2 ∈ Icc (χ (VC z.1)) (χ p.2)}
      let f := partialU E ψ
      let g := partialV E ψ
      let fhat := partialU Ehat (ψ ∘ w)
      let ghat := partialV Ehat (ψ ∘ w)
      ((∫ V in χ (VC p.1)..χ p.2, (ghat (p.1,V))^2) +
        ∫ z in Qhat, |z.1|⁻¹*(ghat z)^2 ∂(volume.prod volume)) ≤
        2*((∫ V in VC p.1..p.2, (g (p.1,V))^2) +
          ∫ z in Q, |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ∧
      (∫ u in p.1..uC p.2, |u|^a*(fhat (u,χ p.2))^2) =
        ∫ u in p.1..uC p.2, |u|^a*(f (u,p.2))^2 := by
  subst E
  exact rr64B1_correctedEnergiesOnPowerStrip hu huE hK hβ hβ1 hst hH hSmall

end CriticalCollapse.RrChainB
