module

public import CriticalCollapse.Proofs.P66ExtB.RadialChart
public import CriticalCollapse.Proofs.P66ExtB.ExteriorIdentification
public import CriticalCollapse.Proofs.P66ExtB.Corner
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.IncomingFrozen
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeBondi
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeComparison
public import CriticalCollapse.Proofs.P66ExtA.IncomingComparisonEstimate
public import CriticalCollapse.Proofs.P66ExtA.NativeExteriorCoverage

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 DoubleNull Geom LocRi191 P66ExtA
open P66ExtB (incomingRadialJet_from_trace)

/-- The scalar on the retained native incoming cone has the same radial
jets as its exterior pullback, including at both retained endpoints. -/
theorem exteriorNative_retainedProfile
    {a X W : ℝ} (hW : 0 < W) {χ R Φ RE ΦE : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc 0 W)) (hχMono : StrictMonoOn χ (Icc 0 W))
    (hχlo : a ≤ χ 0) (hχhi : χ W ≤ X)
    (hR : ContDiffOn ℝ 4 R (Icc a X))
    (hR' : ∀ x ∈ Icc a X, 0 < derivWithin R (Icc a X) x)
    (hΦ : ContDiffOn ℝ 3 Φ (Icc a X))
    (hr : EqOn RE (R ∘ χ) (Icc 0 W)) (hf : EqOn ΦE (Φ ∘ χ) (Icc 0 W)) :
    let JE := Icc (R (χ 0)) (R (χ W))
    let f := Φ ∘ Function.invFunOn R (Icc a (χ W))
    let fE := ΦE ∘ Function.invFunOn RE (Icc 0 W)
    RE '' Icc 0 W = JE ∧
    ∀ ρ ∈ JE, ∀ j ≤ (3 : ℕ), iteratedDerivWithin j fE JE ρ = iteratedDerivWithin j f JE ρ := by
  intro JE f fE
  have hχEnds := hχMono (left_mem_Icc.mpr hW.le) (right_mem_Icc.mpr hW.le) hW
  have hA : a < χ W := hχlo.trans_lt hχEnds
  have hSub : Icc a (χ W) ⊆ Icc a X := Icc_subset_Icc_right hχhi
  have hR'₁ (x : ℝ) (hx : x ∈ Icc a (χ W)) : 0 < derivWithin R (Icc a (χ W)) x := by
    rw [derivWithin_subset hSub (uniqueDiffOn_Icc hA x hx)
      (hR.differentiableOn (by decide) x (hSub hx))]
    exact hR' x (hSub hx)
  obtain ⟨hEnds,hImage,hMap,hLeft,_,hReg⟩ := P66ExtB.radialChart_interval hA (hR.mono hSub) hR'₁
  have hRMono : StrictMonoOn R (Icc a (χ W)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hR.continuousOn.mono hSub)
    intro x hx
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
    exact hR'₁ x (interior_subset hx)
  have hχImage : χ '' Icc 0 W = Icc (χ 0) (χ W) :=
    hχ.image_Icc_of_monotoneOn hW.le hχMono.monotoneOn
  have hχSub : Icc (χ 0) (χ W) ⊆ Icc a (χ W) := Icc_subset_Icc_left hχlo
  have hJE : R '' Icc (χ 0) (χ W) = JE :=
    (hR.continuousOn.mono (hχSub.trans hSub)).image_Icc_of_monotoneOn hχEnds.le
      (hRMono.monotoneOn.mono hχSub)
  have hImg : RE '' Icc 0 W = JE := by
    calc
      RE '' Icc 0 W = (R ∘ χ) '' Icc 0 W := hr.image_eq
      _ = R '' (χ '' Icc 0 W) := (image_image R χ _).symm
      _ = JE := by rw [hχImage,hJE]
  have hJELt : R (χ 0) < R (χ W) :=
    hRMono (hχSub (left_mem_Icc.mpr hχEnds.le)) (right_mem_Icc.mpr hA.le) hχEnds
  have hJSub : JE ⊆ Icc (R a) (R (χ W)) := by
    rw [← hImage,← hJE]
    exact image_mono hχSub
  have hFReg : ContDiffOn ℝ 3 f (Icc (R a) (R (χ W))) :=
    (hΦ.mono hSub).comp (hReg.of_le (by decide)) hMap
  have hFTrace : EqOn (f ∘ RE) ΦE (Icc 0 W) := by
    intro w hw
    have hw' : χ w ∈ Icc a (χ W) := hχSub (hχImage ▸ mem_image_of_mem _ hw)
    change Φ (Function.invFunOn R (Icc a (χ W)) (RE w)) = ΦE w
    rw [hr hw,Function.comp_apply,hLeft hw']
    exact (hf hw).symm
  refine ⟨hImg,?_⟩
  intro ρ hρ j hj
  have hRegj : ContDiffOn ℝ j f (Icc (R a) (R (χ W))) :=
    hFReg.of_le (by exact_mod_cast hj)
  rw [intervalJets_subset hJSub (uniqueDiffOn_Icc hJELt) (uniqueDiffOn_Icc hEnds) hRegj hρ]
  exact incomingRadialJet_from_trace hEnds hJELt hImg hJSub
    hRegj hFTrace ρ (hImg.symm ▸ hρ)

/-- Apply the common-radius comparisons to the profile on the actual
native incoming cone and to the prescribed background radial datum. -/
theorem exteriorNative_incomingComparison
    {n : ℕ} {Λ a t Y W ε C : ℝ} (hat : a < t) (ha : a < 0)
    (hV : 0 < Y) (hYW : Y ≤ W) {V₀ : ℝ} (hV₀ : 0 < V₀)
    {X : ℝ} {H Hi A : ℝ → ℝ}
    (hχ : IsIncrDiffeoOn 4 H Hi (Icc 0 W) (Icc (H 0) (H W)))
    (hl : t ≤ H 0) (hX : H W = X)
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine A Ωd rd φd)
    (hDom : d.domain = kM a t X)
    {Ω r φ Ωb rb φb : ℝ × ℝ → ℝ}
    (hr : r = outgoingChartField H d.radius)
    (hf : φ = outgoingChartField H d.scalar)
    (hSol : IsDoubleNullSolution 3 Λ (exteriorRectangle a t W) Ω r φ)
    (hPos : ∀ p ∈ exteriorRectangle a t W, 0 < partialV (exteriorRectangle a t W) r p)
    {D : Set (ℝ × ℝ)} (hSub : D ⊆ b0P n a V₀) (hD : UniqueDiffOn ℝ D)
    (hBg : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb)
    (hbPos : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rb p)
    (hb0 : rb (a,b0VGamma n a) = 0)
    (hPartners : ∀ w ∈ Icc 0 Y, ∃ v, (a,v) ∈ D ∧ r (a,w) = rb (a,v))
    (hClose : ∀ w v, w ∈ Icc 0 Y → (a,v) ∈ D → r (a,w) = rb (a,v) →
      |φ (a,w)-φb (a,v)| ≤ C*ε ∧
      |bondiDr1 (exteriorRectangle a t W) r φ (a,w)-bondiDr1 D rb φb (a,v)| ≤ C*ε ∧
      |bondiDr2 (exteriorRectangle a t W) r φ (a,w)-bondiDr2 D rb φb (a,v)| ≤ C*ε) :
    let I := Icc a (H Y)
    let R := fun ξ => d.radius (a,ξ)
    let fε := fun ρ => d.scalar (a,Function.invFunOn R I ρ)
    let JE := Icc (R (H 0)) (R (H Y))
    let J := Icc 0 (rb (a,V₀))
    let f := RiiEps.backgroundConeData n a V₀ rb φb
    (fun w => r (a,w)) '' Icc 0 Y = JE ∧ JE ⊆ J ∧
    ∀ ρ ∈ JE, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fε JE ρ - iteratedDerivWithin i f J ρ| ≤ C*ε := by
  intro I R fε JE J f
  let Q := exteriorRectangle a t W
  let QY := exteriorRectangle a t Y
  let IX := Icc a X
  have hW : 0 < W := hV.trans_le hYW
  have hX₀ : a < X := by
    rw [← hX]
    exact (hat.le.trans hl).trans_lt (hχ.strictMonoOn ⟨le_rfl,hW.le⟩ ⟨hW.le,le_rfl⟩ hW)
  have hMap : MapsTo (fun v => (a,v)) IX d.domain := by
    intro v hv
    rw [hDom]
    exact ⟨le_rfl,hat.le,hv⟩
  have hMapQ : MapsTo (fun v => (a,v)) (Icc 0 W) Q := fun _ hv => ⟨⟨le_rfl,hat.le⟩,hv⟩
  have hMapH : MapsTo H (Icc 0 W) IX := fun v hv =>
    ⟨hat.le.trans (hl.trans (hχ.mapsTo hv).1),hX ▸ (hχ.mapsTo hv).2⟩
  have hTop : 0 < partialV d.domain d.radius (a,X) := by
    have hmem : W ∈ Icc 0 W := ⟨hW.le,le_rfl⟩
    have hd := GammaCe.trace_hasDerivWithinAt hMap
      (d.solution.2.2.2.1.differentiableOn (by decide) _ (hMap (hMapH hmem)))
    have hrw := GammaCe.trace_hasDerivWithinAt hMapQ
      (hSol.2.2.2.1.differentiableOn (by decide) _ (hMapQ hmem))
    have hcomp := hd.comp W (hχ.hasDerivWithinAt (by decide) hmem) hMapH
    have hder := (uniqueDiffOn_Icc hW W hmem).eq_deriv _ (hr ▸ hrw) hcomp
    rw [hX] at hder
    exact pos_of_mul_pos_left (hder ▸ (hr ▸ hPos _ (hMapQ hmem))) (hχ.derivWithin_pos (by decide) hmem).le
  have hDp := exteriorIncomingSlope_of_terminal hX₀.le d.solution hMap (fun v hv => by
    by_cases heq : v = a
    · subst v
      rw [(d.centre _ ⟨hMap hv,rfl⟩).1]
    · exact (d.positive _ (hMap hv) (fun h => heq h.symm)).le) hTop
  have hrD := d.solution.2.2.2.1
  have hj (v : ℝ) (hv : v ∈ IX) : 0 < derivWithin R IX v := by
    rw [(GammaCe.trace_hasDerivWithinAt hMap (hrD.differentiableOn (by decide) _ (hMap hv))).derivWithin
      (uniqueDiffOn_Icc hX₀ v hv)]
    exact hDp v hv
  have hInner : Icc (0:ℝ) Y ⊆ Icc 0 W := Icc_subset_Icc_right hYW
  obtain ⟨hImage,hJets⟩ := exteriorNative_retainedProfile hV
    (hχ.contDiffOn.continuousOn.mono hInner) (hχ.strictMonoOn.mono hInner) (hat.le.trans hl)
    (hMapH (hInner ⟨hV.le,le_rfl⟩)).2 (hrD.comp (contDiffOn_const.prodMk contDiffOn_id) hMap) hj
    (d.solution.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hMap)
    (fun w _ => congrFun hr (a,w)) (fun w _ => congrFun hf (a,w))
  change (fun w => r (a,w)) '' Icc 0 Y = JE at hImage
  change ∀ ρ ∈ JE, ∀ j ≤ (3 : ℕ), iteratedDerivWithin j
    (fun x => φ (a,Function.invFunOn (fun z => r (a,z)) (Icc 0 Y) x)) JE ρ =
    iteratedDerivWithin j fε JE ρ at hJets
  have hQY : QY ⊆ Q := Set.prod_mono Subset.rfl hInner
  have hQYDiff : UniqueDiffOn ℝ QY := (uniqueDiffOn_Icc hat).prod (uniqueDiffOn_Icc hV)
  have hQSlice : BondiConv2.fixedUSlice QY a = Icc 0 Y := by
    ext w
    exact ⟨fun h => h.2,fun h => ⟨⟨le_rfl,hat.le⟩,h⟩⟩
  have hPY (w : ℝ) (hw : w ∈ Icc 0 Y) : (a,w) ∈ QY := ⟨⟨le_rfl,hat.le⟩,hw⟩
  have hSolY := Model2.isDoubleNullSolution_mono hSol hQY hQYDiff
  have hTransfer := exteriorBondi_radialRestrict hQY hQYDiff
    (hSol.2.2.2.1.differentiableOn (by decide)) (fun _ _ => rfl : EqOn r r QY)
    (fun _ _ => rfl : EqOn φ φ QY) (m := 2)
    (fun i hi => exteriorBondi_regularity hSol.2.1 hSol.2.2.2.1 hPos hSol.2.2.2.2.1 i (by omega))
  have hJetB := exteriorIncoming_backgroundProfileJets ha hV₀ hBg hbPos hb0 hSub hD
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨hImage,?_,?_⟩
  · rw [← hImage]
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,hv,eq⟩ := hPartners w hw
    have hv' := hSub hv
    have hSlice : MapsTo (fun v => (a,v)) (Icc (b0VGamma n a) V₀) (b0P n a V₀) :=
      fun _ hz => ⟨le_rfl,ha,hz⟩
    have hMono := exteriorSlice_strictMono (hBg.2.2.2.1.differentiableOn (by decide))
      hSlice (fun v hz => hbPos _ (hSlice hz))
    have hL : b0VGamma n a ≤ V₀ := (b0Vchart_neg ha).le.trans hV₀.le
    have hInterval : v ∈ Icc (b0VGamma n a) V₀ := hv'.2.2
    change r (a,w) ∈ Icc 0 (rb (a,V₀))
    rw [eq]
    exact ⟨hb0 ▸ hMono.monotoneOn ⟨le_rfl,hL⟩ hInterval hInterval.1,
      hMono.monotoneOn hInterval ⟨hL,le_rfl⟩ hInterval.2⟩
  · intro ρ hρ i hi
    obtain ⟨w,hw,heq⟩ := (show ρ ∈ (fun w => r (a,w)) '' Icc 0 Y from hImage.symm ▸ hρ)
    change r (a,w) = ρ at heq
    subst ρ
    obtain ⟨v,hv,eq⟩ := hPartners w hw
    have hRad : iteratedDerivWithin i (fun x => φ (a,
        Function.invFunOn (fun z => r (a,z)) (Icc 0 Y) x)) JE (r (a,w)) =
        ((BdBondi.radial Q r)^[i] φ) (a,w) := by
      rw [← hImage,← hQSlice]
      change exteriorBondiRadialAt QY r φ i a (r (a,w)) = _
      have hPosY (z) (hz : z ∈ QY) : 0 < partialV QY r z := by
        rw [Model2.partialV_subset hQY hQYDiff hz
          (hSol.2.2.2.1.differentiableOn (by decide) _ (hQY hz))]
        exact hPos z (hQY hz)
      rw [exteriorNative_radialJets (m := 2) (by decide) hV hQSlice hQYDiff hSolY.2.2.2.1
        hPosY (hSolY.2.2.2.2.1.of_le (by decide)) i hi w hw]
      exact hTransfer i hi (hPY w hw)
    have hBgJet : iteratedDerivWithin i f J (r (a,w)) = ((BdBondi.radial D rb)^[i] φb) (a,v) :=
      eq.symm ▸ hJetB v hv i hi
    rw [← hJets _ hρ i (by omega),hRad,hBgJet]
    have h := hClose w v hw hv eq
    interval_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

/-- Supply the paired scalar estimates on the background carrier used for
the equal-radius incoming comparison. -/
theorem exteriorNative_incomingRows
    {Λ q α η ε C B₁ B₂ : ℝ} (hε : 0 ≤ ε) (hB₁ : B₁ ≤ C) (hB₂ : B₂ ≤ C)
    {Q D E : Set (ℝ × ℝ)} {O r φ rb φb : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSub : E ⊆ D) (hE : UniqueDiffOn ℝ E) (hp : p ∈ E) (hv : 0 ≤ p.2)
    (hDB : IsDoubleNullSolution 3 Λ D O rb φb) (hSlope : ∀ z ∈ D, 0 < partialV D rb z)
    (hFirst : ExteriorNativeFirstRows q α (2*η) B₁ ε Q D r φ rb φb p)
    (hScalar₁ : |bondiDr1 Q r φ p-(1-ε)*bondiDr1 D rb φb p| ≤ B₂*ε*|p.1|^(-1-2*η))
    (hScalar₂ : |bondiDr2 Q r φ p-(1-ε)*bondiDr2 D rb φb p| ≤ B₂*ε*|p.1|^(-2-2*η)) :
    |r p-rb p| ≤ C*(ε*|p.1|^(q+2-2*η)) ∧
    |partialU Q r p-partialU E rb p| ≤ C*(ε*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η))) ∧
    |partialU Q φ p-(1-ε)*partialU E φb p| ≤ C*(ε*|p.1|^(1-α-2*η)) ∧
    |partialV Q φ p-(1-ε)*partialV E φb p| ≤ C*(ε*|p.1|^(q+1-2*η)) ∧
    |bondiDr1 Q r φ p-(1-ε)*bondiDr1 E rb φb p| ≤ C*(ε*|p.1|^(-1-2*η)) ∧
    |bondiDr2 Q r φ p-(1-ε)*bondiDr2 E rb φb p| ≤ C*(ε*|p.1|^(-2-2*η)) := by
  have hr := hDB.2.2.2.1.differentiableOn (by decide)
  have hf := hDB.2.2.2.2.1.differentiableOn (by decide)
  have eR := Model2.partialU_subset hSub hE hp (hr p (hSub hp))
  have eF := Model2.partialU_subset hSub hE hp (hf p (hSub hp))
  have eV := Model2.partialV_subset hSub hE hp (hf p (hSub hp))
  have eRad := exteriorBondi_radialRestrict hSub hE hr
    (fun _ _ => rfl : EqOn rb rb E) (fun _ _ => rfl : EqOn φb φb E) (m := 2)
    (fun i hi => exteriorBondi_regularity hDB.2.1 hDB.2.2.2.1 hSlope hDB.2.2.2.2.1 i (by omega))
  have grow {B z x : ℝ} (hBC : B ≤ C) (h : z ≤ B*ε*x) (hx : 0 ≤ x) : z ≤ C*(ε*x) := by
    rw [← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hε) hx)
  obtain ⟨b₀,b₁,b₂,b₃⟩ := hFirst
  rw [eR,eF,eV]
  change _ ∧ _ ∧ _ ∧ _ ∧
    |bondiDr1 Q r φ p-(1-ε)*((BdBondi.radial E rb)^[1] φb) p| ≤ _ ∧
    |bondiDr2 Q r φ p-(1-ε)*((BdBondi.radial E rb)^[2] φb) p| ≤ _
  rw [eRad 1 (by decide) hp,eRad 2 (by decide) hp]
  exact ⟨grow hB₁ b₀ (by positivity),grow hB₁ b₁ (by positivity),grow hB₁ b₂ (by positivity),
    grow hB₁ b₃ (by positivity),grow hB₂ hScalar₁ (by positivity),grow hB₂ hScalar₂ (by positivity)⟩

end CriticalCollapse.Cond
