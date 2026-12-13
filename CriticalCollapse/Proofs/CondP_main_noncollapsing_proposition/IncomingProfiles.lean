module

public import CriticalCollapse.Proofs.NonColl.IncomingEqualRadius
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.PaperIncomingRange
public import CriticalCollapse.Proofs.RiiEps.BackgroundCarrier
public import CriticalCollapse.Proofs.RiiEps.BondiSliceIdentification
public import CriticalCollapse.Proofs.RiiEps.RadialRestrictions

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BnChainB BondiConv2
open scoped Classical

set_option autoImplicit false

/-- A scalar profile realized on a closed incoming segment gives exactly the
Bondi derivatives on the ambient carrier, including at both endpoints. -/
theorem mainNoncollapsing_incomingProfileJets
    {D : Set (ℝ × ℝ)} {Λ a l h : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hlh : l < h) (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSlice : MapsTo (fun v => (a,v)) (Icc l h) D)
    (hSlope : ∀ v ∈ Icc l h, 0 < partialV D r (a,v))
    (hRealize : ∀ v ∈ Icc l h, f (r (a,v)) = φ (a,v)) :
    let J := Icc (r (a,l)) (r (a,h))
    StrictMonoOn (fun v => r (a,v)) (Icc l h) ∧
    BijOn (fun v => r (a,v)) (Icc l h) J ∧
    ContDiffOn ℝ 2 f J ∧
    ∀ v ∈ Icc l h, ∀ j ≤ 2,
      iteratedDerivWithin j f J (r (a,v)) = ((BdBondi.radial D r)^[j] φ) (a,v) := by
  intro J
  obtain ⟨hMono,hBij,hReg,hJets⟩ := NonColl.incomingConeBondiJetIdentities hlh hSol.2.1 hSlice
    (hSol.2.2.2.1.of_le (by norm_num)) (hSol.2.2.2.2.1.of_le (by norm_num)) hSlope
  have hEq : EqOn f (coneDatum a l h r φ) J := by
    intro ρ hρ
    obtain ⟨v,hv,rfl⟩ := hBij.surjOn hρ
    exact (hRealize v hv).trans (hJets v hv).1.symm
  refine ⟨hMono,hBij,hReg.congr hEq,?_⟩
  intro v hv j hj
  rw [iteratedDerivWithin_congr hEq (hBij.mapsTo hv)]
  interval_cases j
  · simpa only [iteratedDerivWithin_zero, Function.iterate_zero_apply] using (hJets v hv).1
  · exact (hJets v hv).2.1
  · simpa only [show (2 : ℕ) = 1 + 1 by decide, Function.iterate_succ_apply',
      Function.iterate_zero_apply] using (hJets v hv).2.2

/-- Match a regional profile to the scalar on the assembled cone using only
the radius and scalar trace identities. Here the regional outgoing coordinate
may be different, and the regional inverse is the inverse of the Bondi map. -/
theorem mainNoncollapsing_incomingBondiImage
    {S : Set (ℝ × ℝ)} {a l h l' h' : ℝ} {r φ r' φ' : ℝ × ℝ → ℝ} {χ : ℝ → ℝ}
    (hSlice : fixedUSlice S a = Icc l' h')
    (hχ : BijOn χ (Icc l h) (Icc l' h'))
    (hMono : StrictMonoOn (fun v => r (a,v)) (Icc l h))
    (hTrace : ∀ v ∈ Icc l h, r' (a,χ v) = r (a,v) ∧ φ' (a,χ v) = φ (a,v)) :
    fixedUSlice (Gt36.bondiMap r' '' S) a = (fun v => r (a,v)) '' Icc l h ∧
    ∀ v ∈ Icc l h,
      φ' (Function.invFunOn (Gt36.bondiMap r') S (a, r (a,v))) = φ (a,v) := by
  rw [RiiEps.fixed_u_bondi_image, hSlice]
  refine ⟨?_,?_⟩
  · ext ρ
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨v,hv,rfl⟩ := hχ.surjOn hw
      exact ⟨v,hv,(hTrace v hv).1.symm⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨χ v,hχ.mapsTo hv,(hTrace v hv).1⟩
  · intro v hv
    have hp : (a,χ v) ∈ S := by
      change χ v ∈ fixedUSlice S a
      rw [hSlice]
      exact hχ.mapsTo hv
    have hMap : Gt36.bondiMap r' (a,χ v) = (a,r (a,v)) :=
      Prod.ext rfl (hTrace v hv).1
    let q := Function.invFunOn (Gt36.bondiMap r') S (a,r (a,v))
    obtain ⟨hq,hqEq⟩ : q ∈ S ∧ Gt36.bondiMap r' q = (a,r (a,v)) :=
      Function.invFunOn_pos ⟨(a,χ v),hp,hMap⟩
    have hq₁ : q.1 = a := congrArg Prod.fst hqEq
    have hq₂ : q.2 ∈ Icc l' h' := by
      rw [← hSlice]
      change (a,q.2) ∈ S
      rwa [← hq₁, Prod.eta]
    obtain ⟨w,hw,hwEq⟩ := hχ.surjOn hq₂
    have hwR : r (a,w) = r (a,v) := calc
      _ = r' (a,χ w) := (hTrace w hw).1.symm
      _ = r' q := congrArg r' (Prod.ext hq₁.symm hwEq)
      _ = _ := congrArg Prod.snd hqEq
    have hwv := hMono.injOn hw hv hwR
    have hq' : q = (a,χ v) := Prod.ext hq₁ (hwv ▸ hwEq.symm)
    change φ' q = φ (a,v)
    rw [hq']
    exact (hTrace v hv).2

/-- The background profile in the regional interfaces uses twice the
radius for its inverse. It realizes the original scalar on the full cone. -/
theorem mainNoncollapsing_backgroundProfileTrace {n : ℕ} {a V₀ : ℝ}
    {r φ : ℝ × ℝ → ℝ}
    (hMono : StrictMonoOn (fun v => r (a,v)) (Icc (b0VGamma n a) V₀)) :
    ∀ v ∈ Icc (b0VGamma n a) V₀,
      RiiEps.backgroundConeData n a V₀ r φ (r (a,v)) = φ (a,v) := by
  have hInj : InjOn (fun v => 2 * r (a,v)) (Icc (b0VGamma n a) V₀) :=
    fun v hv w hw he => hMono.injOn hv hw (mul_left_cancel₀ two_ne_zero he)
  intro v hv
  exact congrArg (fun w => φ (a,w)) (hInj.leftInvOn_invFunOn hv)

/-- The same incoming profile can be differentiated on its full radial
interval and evaluated using any smaller closed cone segment that realizes it. -/
theorem mainNoncollapsing_incomingProfileJets_restrict
    {D : Set (ℝ × ℝ)} {Λ a l h ρ₀ ρ₁ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hlh : l < h) (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSlice : MapsTo (fun v => (a,v)) (Icc l h) D)
    (hSlope : ∀ v ∈ Icc l h, 0 < partialV D r (a,v))
    (hRealize : ∀ v ∈ Icc l h, f (r (a,v)) = φ (a,v))
    (hLow : ρ₀ ≤ r (a,l)) (hHigh : r (a,h) ≤ ρ₁)
    (hReg : ContDiffOn ℝ 2 f (Icc ρ₀ ρ₁)) :
    ∀ v ∈ Icc l h, ∀ j ≤ 2,
      iteratedDerivWithin j f (Icc ρ₀ ρ₁) (r (a,v)) = ((BdBondi.radial D r)^[j] φ) (a,v) := by
  obtain ⟨hMono,hBij,_,hJets⟩ :=
    mainNoncollapsing_incomingProfileJets hlh hSol hSlice hSlope hRealize
  have hEnds := hMono ⟨le_rfl,hlh.le⟩ ⟨hlh.le,le_rfl⟩ hlh
  intro v hv j hj
  rw [← RiiEps.radial_restriction_jets hEnds (hLow.trans_lt (hEnds.trans_le hHigh))
    (Icc_subset_Icc hLow hHigh) hReg j hj _ (hBij.mapsTo hv)]
  exact hJets v hv j hj

/-- A comparison of the two radial profiles on their own intervals gives
the frozen scalar and Bondi estimates at an arbitrary equal-radius pair. -/
theorem mainNoncollapsing_equalRadiusFromProfiles
    {D E : Set (ℝ × ℝ)} {a v w B : ℝ} {r φ r' φ' : ℝ × ℝ → ℝ}
    {I J : Set ℝ} {f g : ℝ → ℝ}
    (hEq : r (a,v) = r' (a,w)) (hMem : r (a,v) ∈ I)
    (hFirst : ∀ j ≤ 2,
      iteratedDerivWithin j f I (r (a,v)) = ((BdBondi.radial D r)^[j] φ) (a,v))
    (hSecond : ∀ j ≤ 2,
      iteratedDerivWithin j g J (r' (a,w)) = ((BdBondi.radial E r')^[j] φ') (a,w))
    (hCompare : ∀ ρ ∈ I, ∀ j ≤ 2, |iteratedDerivWithin j f I ρ - iteratedDerivWithin j g J ρ| ≤ B) :
    |φ (a,v) - φ' (a,w)| ≤ B ∧
    |bondiDr1 D r φ (a,v) - bondiDr1 E r' φ' (a,w)| ≤ B ∧
    |bondiDr2 D r φ (a,v) - bondiDr2 E r' φ' (a,w)| ≤ B := by
  have h (j : ℕ) (hj : j ≤ 2) :
      |((BdBondi.radial D r)^[j] φ) (a,v) -
        ((BdBondi.radial E r')^[j] φ') (a,w)| ≤ B := by
    rw [← hFirst j hj, ← hSecond j hj, ← hEq]
    exact hCompare _ hMem j hj
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩

/-- The full background radial profile, differentiated on the full cone,
has the Bondi jets of the negative paper chart at every negative label.
A closed paper interval containing the comparison point suffices. -/
theorem mainNoncollapsing_paperProfileJets
    {n : ℕ} (hn : 1 ≤ n) {Λ a V₀ : ℝ} (ha : a < 0) (hV₀ : 0 < V₀)
    {Ωb rb φb Ω r φ : ℝ × ℝ → ℝ}
    (hFull : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb)
    (hFullSlope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rb p)
    (hCentre : rb (a,b0VGamma n a) = 0)
    (hPaper : IsDoubleNullSolution 3 Λ (b0D a) Ω r φ)
    (hPaperSlope : ∀ p ∈ b0D a, 0 < partialV (b0D a) r p)
    (hr : EqOn (rb ∘ toUV n) r (b0D a)) (hφ : EqOn (φb ∘ toUV n) φ (b0D a)) :
    let J := Icc 0 (rb (a,V₀))
    let f := RiiEps.backgroundConeData n a V₀ rb φb
    ∀ v ∈ Ico a 0, ∀ j ≤ 2,
      iteratedDerivWithin j f J (r (a,v)) = ((BdBondi.radial (b0D a) r)^[j] φ) (a,v) := by
  intro J f v hv
  have hOld := (b0Vchart_neg (n := n) ha).trans hV₀
  have hFullSlice : MapsTo (fun V => (a,V)) (Icc (b0VGamma n a) V₀) (b0P n a V₀) :=
    fun _ hV => ⟨le_rfl,ha,hV.1,hV.2⟩
  obtain ⟨hFullMono,_,_,_⟩ := NonColl.incomingConeBondiJetIdentities hOld hFull.2.1 hFullSlice
    (hFull.2.2.2.1.of_le (by norm_num)) (hFull.2.2.2.2.1.of_le (by norm_num))
    (fun _ hV => hFullSlope _ (hFullSlice hV))
  have hFullVal := mainNoncollapsing_backgroundProfileTrace (φ := φb) hFullMono
  have hReg : ContDiffOn ℝ 2 f J := by
    change ContDiffOn ℝ 2 f (Icc 0 (rb (a,V₀)))
    rw [← hCentre]
    exact (mainNoncollapsing_incomingProfileJets hOld hFull hFullSlice
      (fun _ hV => hFullSlope _ (hFullSlice hV)) hFullVal).2.2.1
  let b := max v (a / 2)
  have hb : b < 0 := max_lt hv.2 (div_neg_of_neg_of_pos ha two_pos)
  have hab : a < b := (show a < a / 2 by linarith).trans_le (le_max_right _ _)
  have hPaperSlice : MapsTo (fun w => (a,w)) (Icc a b) (b0D a) :=
    fun _ hw => ⟨le_rfl,hw.1,hw.2.trans_lt hb⟩
  have hChart (w : ℝ) (hw : w ∈ Icc a b) : b0Vchart n w ∈ Icc (b0VGamma n a) V₀ := by
    have hw' := hw.2.trans_lt hb
    exact ⟨(b0Vchart_le_iff hn ha hw').2 hw.1,((b0Vchart_neg (n := n) hw').trans hV₀).le⟩
  have hRealize (w : ℝ) (hw : w ∈ Icc a b) : f (r (a,w)) = φ (a,w) := by
    have hR : rb (a,b0Vchart n w) = r (a,w) := hr (hPaperSlice hw)
    have hP : φb (a,b0Vchart n w) = φ (a,w) := hφ (hPaperSlice hw)
    rw [← hR,← hP]
    exact hFullVal _ (hChart w hw)
  have hLow : 0 ≤ r (a,a) :=
    ((hr (hPaperSlice ⟨le_rfl,hab.le⟩)).symm.trans hCentre).symm.le
  have hHigh : r (a,b) ≤ rb (a,V₀) :=
    hr (hPaperSlice ⟨hab.le,le_rfl⟩) ▸
      hFullMono.monotoneOn (hChart b ⟨hab.le,le_rfl⟩) ⟨hOld.le,le_rfl⟩
        (hChart b ⟨hab.le,le_rfl⟩).2
  exact mainNoncollapsing_incomingProfileJets_restrict hab hPaper hPaperSlice
    (fun _ hw => hPaperSlope _ (hPaperSlice hw)) hRealize hLow hHigh hReg v
    ⟨hv.1,le_max_left _ _⟩

/-- The first-strip comparison's piecewise background cone profiles agree
with the full-chart profile throughout the fixed radial interval. -/
theorem mainNoncollapsing_firstStripBackgroundProfile
    {n : ℕ} (hn : 1 ≤ n) {a V₀ : ℝ} (ha : a < 0)
    {P : Set (ℝ × ℝ)} {r φ rV φV rb φb : ℝ × ℝ → ℝ}
    (hExt : ∀ V ∈ Icc 0 V₀, (a,V) ∈ P)
    (hrV : EqOn rb rV P) (hφV : EqOn φb φV P)
    (hr : EqOn (rb ∘ toUV n) r (b0D a)) (hφ : EqOn (φb ∘ toUV n) φ (b0D a))
    (hImg : BijOn (fun V => rb (a,V)) (Icc (b0VGamma n a) V₀) (Icc 0 (rb (a,V₀)))) :
    let rC := fun p : ℝ × ℝ => if p ∈ P then rV p else r (p.1,b0vOfV n p.2)
    let φC := fun p : ℝ × ℝ => if p ∈ P then φV p else φ (p.1,b0vOfV n p.2)
    EqOn (RiiEps.backgroundConeData n a V₀ rC φC)
      (RiiEps.backgroundConeData n a V₀ rb φb) (Icc 0 (rb (a,V₀))) := by
  classical
  intro rC φC
  let I := Icc (b0VGamma n a) V₀
  have hEq (V : ℝ) (hV : V ∈ I) : rC (a,V) = rb (a,V) ∧ φC (a,V) = φb (a,V) := by
    by_cases hp : (a,V) ∈ P
    · exact ⟨(ite_eq_left hp).trans (hrV hp).symm,(ite_eq_left hp).trans (hφV hp).symm⟩
    · have hNeg : V < 0 := lt_of_not_ge (fun h => hp (hExt V ⟨h,hV.2⟩))
      have hInv := b0Vchart_b0vOfV hn hNeg
      have hv := b0vOfV_neg (n := n) hNeg
      have hp' : (a,b0vOfV n V) ∈ b0D a :=
        ⟨le_rfl,(b0Vchart_le_iff hn ha hv).1 (hInv.symm ▸ hV.1),hv⟩
      have hR : rb (a,b0Vchart n (b0vOfV n V)) = r (a,b0vOfV n V) := hr hp'
      have hΦ : φb (a,b0Vchart n (b0vOfV n V)) = φ (a,b0vOfV n V) := hφ hp'
      rw [hInv] at hR hΦ
      exact ⟨(ite_eq_right hp).trans hR.symm,(ite_eq_right hp).trans hΦ.symm⟩
  have hInj : InjOn (fun V => 2 * rb (a,V)) I :=
    fun _ hV _ hW h => hImg.injOn hV hW (mul_left_cancel₀ two_ne_zero h)
  have hInjC : InjOn (fun V => 2 * rC (a,V)) I := by
    intro V hV W hW h
    exact hInj hV hW (by simpa only [(hEq V hV).1,(hEq W hW).1] using h)
  intro ρ hρ
  obtain ⟨V,hV,rfl⟩ := hImg.surjOn hρ
  change φC (a,Function.invFunOn (fun W => 2 * rC (a,W)) I (2 * rb (a,V))) =
    φb (a,Function.invFunOn (fun W => 2 * rb (a,W)) I (2 * rb (a,V)))
  rw [hInj.leftInvOn_invFunOn hV, ← (hEq V hV).1, hInjC.leftInvOn_invFunOn hV]
  exact (hEq V hV).2

/-- Every existing equal-radius first-strip pair satisfies the three M4
bounds. The estimate uses the closed strip at both ends and only needs
existence of the background partner when the bound is applied. -/
theorem mainNoncollapsing_firstStripIncomingOfProfile
    {n : ℕ} {Λ a l h V₀ B : ℝ} (hlh : l < h) {S D : Set (ℝ × ℝ)}
    {Ωe re φe re' φe' rb φb r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ωe re φe)
    (hSlice : fixedUSlice S a = Icc l h)
    (hSub : S ⊆ D)
    (hSlope : ∀ p ∈ D, 0 < partialV D re p)
    (hr : EqOn re' re S) (hφ : EqOn φe' φe S) :
    let Je := fixedUSlice (Gt36.bondiMap re' '' S) a
    let J := Icc 0 (rb (a,V₀))
    let f := RiiEps.backgroundConeData n a V₀ rb φb
    let fe := fun ρ => φe' (Function.invFunOn (Gt36.bondiMap re') S (a,ρ))
    (∀ v ∈ Ico a 0, ∀ j ≤ 2,
      iteratedDerivWithin j f J (r (a,v)) = ((BdBondi.radial (b0D a) r)^[j] φ) (a,v)) →
    (∀ ρ ∈ Je, ∀ j ≤ 2, |iteratedDerivWithin j fe Je ρ - iteratedDerivWithin j f J ρ| ≤ B) →
    ∀ w v, w ∈ Icc l h → v ∈ Ico a 0 → re (a,w) = r (a,v) →
      |φe (a,w) - φ (a,v)| ≤ B ∧
      |bondiDr1 D re φe (a,w) - bondiDr1 (b0D a) r φ (a,v)| ≤ B ∧
      |bondiDr2 D re φe (a,w) - bondiDr2 (b0D a) r φ (a,v)| ≤ B := by
  intro Je J f fe hBg hCompare
  have hMap (w : ℝ) (hw : w ∈ Icc l h) : (a,w) ∈ S := by
    change w ∈ fixedUSlice S a
    rwa [hSlice]
  have hMapD : MapsTo (fun w => (a,w)) (Icc l h) D := fun w hw => hSub (hMap w hw)
  have hPos : ∀ w ∈ Icc l h, 0 < partialV D re (a,w) := fun w hw => hSlope _ (hMapD hw)
  obtain ⟨hMono,_,_,_⟩ := NonColl.incomingConeBondiJetIdentities hlh hSol.2.1 hMapD
    (hSol.2.2.2.1.of_le (by norm_num)) (hSol.2.2.2.2.1.of_le (by norm_num)) hPos
  obtain ⟨hImage,hTrace⟩ := mainNoncollapsing_incomingBondiImage hSlice (bijOn_id (Icc l h)) hMono
    (fun w hw => ⟨hr (hMap w hw),hφ (hMap w hw)⟩)
  obtain ⟨_,hBij,_,hE⟩ := mainNoncollapsing_incomingProfileJets (f := fe) hlh hSol hMapD hPos hTrace
  have hCont : ContinuousOn (fun w => re (a,w)) (Icc l h) :=
    hSol.2.2.2.1.continuousOn.comp (by fun_prop) hMapD
  have hJ : Je = Icc (re (a,l)) (re (a,h)) :=
    hImage.trans (hCont.image_Icc_of_monotoneOn hlh.le hMono.monotoneOn)
  intro w v hw hv he
  rw [hJ] at hCompare
  exact mainNoncollapsing_equalRadiusFromProfiles he (hBij.mapsTo hw) (hE w hw) (hBg v hv) hCompare

/-- Transfer the two regional scalar profiles to the incoming cut on the
joined rectangle. The background comparison uses the original chart and its
own derivative domain, even when the regional estimates use the full cone. -/
theorem mainNoncollapsing_joinedIncomingComparison
    {n : ℕ} (hn : 4 ≤ n) {Λ a V₀ Cbg : ℝ} (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀)
    {Ω r φ ΩV rV φV Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (Elem.b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV)
    (hFull : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb)
    (hFullSlope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rb p)
    (hCentre : rb (a,b0VGamma n a) = 0)
    {D : Set (ℝ × ℝ)} {ΩT rT φT : ℝ × ℝ → ℝ} {lo sharp B : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D ΩT rT φT)
    (hLo : lo < 0) (hSharp : 0 < sharp)
    (hSlice : MapsTo (fun w => (a,w)) (Icc lo sharp) D)
    (hSlope : ∀ w ∈ Icc lo sharp, 0 < partialV D rT (a,w))
    (hLower : rV (a,b0VC n Λ a) ≤ rT (a,lo))
    (hUpper : rT (a,sharp) ≤ rV (a,V₀)) :
    let P := regionIIV n (Elem.b0c n) Λ a ∪ regionExt a V₀
    let J := Icc 0 (rb (a,V₀))
    let f := RiiEps.backgroundConeData n a V₀ rb φb
    let J₂ := Icc (rT (a,lo)) (rT (a,0))
    let JE := Icc (rT (a,0)) (rT (a,sharp))
    b0VGamma n a ≤ b0VC n Λ a →
    EqOn rb rV P → EqOn φb φV P →
    ∀ f₂ fE : ℝ → ℝ,
    (∀ w ∈ Icc lo 0, f₂ (rT (a,w)) = φT (a,w)) →
    (∀ w ∈ Icc 0 sharp, fE (rT (a,w)) = φT (a,w)) →
    (∀ ρ ∈ J₂, ∀ j ≤ 2, |iteratedDerivWithin j f₂ J₂ ρ - iteratedDerivWithin j f J ρ| ≤ B) →
    (∀ ρ ∈ JE, ∀ j ≤ 2, |iteratedDerivWithin j fE JE ρ - iteratedDerivWithin j f J ρ| ≤ B) →
    (∀ w ∈ Icc lo sharp, ∃ v, (a,v) ∈ P ∧ rT (a,w) = rV (a,v)) ∧
    ∀ w v, w ∈ Icc lo sharp → (a,v) ∈ P → rT (a,w) = rV (a,v) →
      |φT (a,w) - φV (a,v)| ≤ B ∧
      |bondiDr1 D rT φT (a,w) - bondiDr1 P rV φV (a,v)| ≤ B ∧
      |bondiDr2 D rT φT (a,w) - bondiDr2 P rV φV (a,v)| ≤ B := by
  intro P J f J₂ JE hLL hEqR hEqφ f₂ fE hRealize₂ hRealizeE hCompare₂ hCompareE
  have hCurve : b0VC n Λ a < V₀ := (b0Vchart_neg (b0vC_neg n hΛ ha)).trans hV₀
  have hOld : b0VGamma n a < V₀ := (b0Vchart_neg ha).trans hV₀
  have hBgSlice (v : ℝ) := mainNoncollapsing_incomingBackgroundSlice hn hΛ ha hV₀.le (V := v)
  have hBgSol : IsDoubleNullSolution 3 Λ P ΩV rV φV := hBg.2.2.2.1
  have hBgSlope : ∀ p ∈ P, 0 < partialV P rV p := fun p hp => (hBg.2.2.2.2.2.2.1 p hp).2
  have hFullSlice : MapsTo (fun v => (a,v)) (Icc (b0VGamma n a) V₀) (b0P n a V₀) :=
    fun _ hv => ⟨le_rfl,ha,hv.1,hv.2⟩
  obtain ⟨hFullMono,_,_,_⟩ := NonColl.incomingConeBondiJetIdentities hOld hFull.2.1 hFullSlice
    (hFull.2.2.2.1.of_le (by norm_num)) (hFull.2.2.2.2.1.of_le (by norm_num))
    (fun _ hv => hFullSlope _ (hFullSlice hv))
  have hFullTrace := mainNoncollapsing_backgroundProfileTrace (φ := φb) hFullMono
  have hReg : ContDiffOn ℝ 2 f J := by
    change ContDiffOn ℝ 2 f (Icc 0 (rb (a,V₀)))
    rw [← hCentre]
    exact (mainNoncollapsing_incomingProfileJets hOld hFull hFullSlice
      (fun _ hv => hFullSlope _ (hFullSlice hv)) hFullTrace).2.2.1
  have hVal (v : ℝ) (hv : v ∈ Icc (b0VC n Λ a) V₀) : f (rV (a,v)) = φV (a,v) := by
    rw [← hEqR ((hBgSlice v).2 hv), ← hEqφ ((hBgSlice v).2 hv)]
    exact hFullTrace v ⟨hLL.trans hv.1,hv.2⟩
  have hLow : 0 ≤ rV (a,b0VC n Λ a) :=
    (hBg.2.2.2.2.2.2.1 _ ((hBgSlice _).2 ⟨le_rfl,hCurve.le⟩)).1.le
  have hEnd : rV (a,V₀) = rb (a,V₀) := (hEqR ((hBgSlice _).2 ⟨hCurve.le,le_rfl⟩)).symm
  have hBgJets := mainNoncollapsing_incomingProfileJets_restrict hCurve hBgSol
    (fun _ hv => (hBgSlice _).2 hv) (fun _ hv => hBgSlope _ ((hBgSlice _).2 hv))
    hVal hLow hEnd.le hReg
  have hSub₂ : Icc lo 0 ⊆ Icc lo sharp := Icc_subset_Icc_right hSharp.le
  have hSubE : Icc 0 sharp ⊆ Icc lo sharp := Icc_subset_Icc_left hLo.le
  obtain ⟨hMono₂,hBij₂,_,hJets₂⟩ := mainNoncollapsing_incomingProfileJets hLo hSol
    (hSlice.mono hSub₂ Subset.rfl) (fun _ hw => hSlope _ (hSub₂ hw)) hRealize₂
  obtain ⟨hMonoE,hBijE,_,hJetsE⟩ := mainNoncollapsing_incomingProfileJets hSharp hSol
    (hSlice.mono hSubE Subset.rfl) (fun _ hw => hSlope _ (hSubE hw)) hRealizeE
  obtain ⟨_, _, _, hRange⟩ := mainNoncollapsing_incomingBackgroundRange hn hΛ ha hV₀.le hBg
  have hMiddle₂ : rT (a,lo) ≤ rT (a,0) :=
    hMono₂.monotoneOn ⟨le_rfl,hLo.le⟩ ⟨hLo.le,le_rfl⟩ hLo.le
  have hMiddleE : rT (a,0) ≤ rT (a,sharp) :=
    hMonoE.monotoneOn ⟨le_rfl,hSharp.le⟩ ⟨hSharp.le,le_rfl⟩ hSharp.le
  constructor
  · intro w hw
    apply (hRange _).2
    rcases le_total w 0 with h | h
    · have hh := hBij₂.mapsTo (show w ∈ Icc lo 0 from ⟨hw.1,h⟩)
      exact ⟨hLower.trans hh.1,hh.2.trans (hMiddleE.trans hUpper)⟩
    · have hh := hBijE.mapsTo (show w ∈ Icc 0 sharp from ⟨h,hw.2⟩)
      exact ⟨hLower.trans (hMiddle₂.trans hh.1),hh.2.trans hUpper⟩
  · intro w v hw hv he
    have hV := hBgJets v ((hBgSlice v).1 hv)
    rcases le_total w 0 with h | h
    · have hw₂ : w ∈ Icc lo 0 := ⟨hw.1,h⟩
      exact mainNoncollapsing_equalRadiusFromProfiles he (hBij₂.mapsTo hw₂)
        (hJets₂ w hw₂) hV hCompare₂
    · have hwE : w ∈ Icc 0 sharp := ⟨h,hw.2⟩
      exact mainNoncollapsing_equalRadiusFromProfiles he (hBijE.mapsTo hwE)
        (hJetsE w hwE) hV hCompareE

end CriticalCollapse.Cond
