module

public import CriticalCollapse.Proofs.RiEps.BondiCompactCubic
public import CriticalCollapse.Proofs.RrChainB.BondiDifferences
public import CriticalCollapse.Proofs.Ri211.Region

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps Alg30 Ri211 Filter Topology

/-- The full background Region I image has a continuous inverse. At
each image point a negative upper cutoff on u contains a relative
neighborhood, and its preimage is compact. -/
theorem rr63Dc2Cons_backgroundInverse
    {a K uIn : ℝ} {r : ℝ × ℝ → ℝ} (ha : 0 ≤ a+2) (hK : 0 < K)
    (hr : ContDiffOn ℝ 3 r (regionK a K uIn))
    (hV : ∀ p ∈ regionK a K uIn, 0 < partialV (regionK a K uIn) r p) :
    let D := regionK a K uIn
    let chart := Gt36.bondiMap r
    InjOn chart D ∧ ContinuousOn (Function.invFunOn chart D) (chart '' D) := by
  intro D chart
  have hslices (u : ℝ) : ({v : ℝ | (u,v) ∈ D}).OrdConnected := by
    by_cases hs : uIn ≤ u ∧ u < 0
    · have he : {v : ℝ | (u,v) ∈ D} = Icc u (-(K*|u|^(a+2))) := by
        ext v
        simp [D,regionK,hs.1,hs.2]
      rw [he]
      exact ordConnected_Icc
    · have he : {v : ℝ | (u,v) ∈ D} = ∅ := by
        ext v
        simp only [D,regionK,mem_ofPred_eq,mem_empty_iff_false,iff_false]
        exact fun hv => hs ⟨hv.1,hv.2.1⟩
      rw [he]
      exact ordConnected_empty
  have hi : InjOn chart D := Gt36.gt36_injOn hslices (hr.differentiableOn (by norm_num)) hV
  refine ⟨hi,?_⟩
  rintro y ⟨p,hp,rfl⟩
  let w := p.1/2
  have hpU : p.1 < 0 := hp.2.1
  have hpw : p.1 < w := by dsimp [w]; linarith only [hpU]
  have hw : w < 0 := by dsimp [w]; linarith only [hpU]
  let T := {q : ℝ × ℝ | q ∈ D ∧ q.1 ≤ w}
  have hTD : T ⊆ D := fun _ h => h.1
  have hpT : p ∈ T := ⟨hp,hpw.le⟩
  have hTc : IsClosed T := by
    have hCurve : Continuous (fun q : ℝ × ℝ => -(K*|q.1|^(a+2))) :=
      (continuous_const.mul (continuous_fst.abs.rpow_const (fun _ => Or.inr ha))).neg
    convert ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd hCurve)))) using 1
    ext q
    simp only [T,D,regionK,mem_ofPred_eq,mem_inter_iff]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2.1,h.1.2.2.2⟩,
      fun h => ⟨⟨h.1,h.2.1.trans_lt hw,h.2.2.1,h.2.2.2⟩,h.2.1⟩⟩
  have hT : IsCompact T := by
    apply (isCompact_Icc (a := (uIn,uIn)) (b := (w,0))).of_isClosed_subset hTc
    intro q hq
    exact ⟨⟨hq.1.1,hq.1.1.trans hq.1.2.2.1⟩,
      ⟨hq.2,hq.1.2.2.2.trans (neg_nonpos.mpr
        (mul_nonneg hK.le (Real.rpow_nonneg (abs_nonneg _) _)))⟩⟩
  have hB : ContinuousOn chart D := continuous_fst.continuousOn.prodMk hr.continuousOn
  have hCT := Gt36.gt36_continuousOn_invFunOn hT (hB.mono hTD) (hi.mono hTD)
  have hEq : EqOn (Function.invFunOn chart T) (Function.invFunOn chart D) (chart '' T) := by
    rintro _ ⟨q,hq,rfl⟩
    rw [(hi.mono hTD).leftInvOn_invFunOn hq,hi.leftInvOn_invFunOn (hTD hq)]
  have hNear : chart '' T ∈ 𝓝[chart '' D] (chart p) := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_lt continuous_fst continuous_const |>.mem_nhds
        (show (chart p).1 < w from hpw))] with _ hy hyw
    rcases hy with ⟨q,hq,rfl⟩
    exact mem_image_of_mem chart ⟨hq,hyw.le⟩
  have hCT' := (hCT.congr hEq.symm) (chart p) (mem_image_of_mem chart hpT)
  have hle : 𝓝[chart '' D] (chart p) ≤ 𝓝[chart '' T] (chart p) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hNear)
  exact hCT'.tendsto.mono_left hle

/-- Smoothness through order three on the entire punctured background
Bondi image, including the boundary of the comparison region. -/
theorem rr63Dc2Cons_backgroundInverseC3
    {a K uIn : ℝ} {r : ℝ × ℝ → ℝ} (ha : 0 ≤ a+2) (hK : 0 < K)
    (hD : UniqueDiffOn ℝ (regionK a K uIn))
    (hr : ContDiffOn ℝ 3 r (regionK a K uIn))
    (hV : ∀ p ∈ regionK a K uIn, 0 < partialV (regionK a K uIn) r p) :
    let D := regionK a K uIn
    let chart := Gt36.bondiMap r
    InjOn chart D ∧ ContDiffOn ℝ 3 (Function.invFunOn chart D) (chart '' D) := by
  classical
  intro D chart
  obtain ⟨hi,hc⟩ := rr63Dc2Cons_backgroundInverse ha hK hr hV
  let e (p : ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    if h : partialV D r p ≠ 0 then
      Gt36.bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have he : ∀ p ∈ D, HasFDerivWithinAt chart (e p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) D p := by
    intro p hp
    dsimp [e]
    rw [dite_eq_left (hV p hp).ne']
    change HasFDerivWithinAt chart (Gt36.bondiDifferential (partialU D r p) (partialV D r p)) D p
    have h := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hr.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
    change HasFDerivWithinAt chart
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ r D p)) D p at h
    rw [Calc.fderivWithin_eq_partials] at h
    exact h
  have hChart : ContDiffOn ℝ (2+1:ℕ) chart D := contDiffOn_fst.prodMk hr
  exact ⟨hi,Gt36.gt36_inverse_contDiffOn hD hChart e he hc
    (surjOn_image chart D).mapsTo_invFunOn (surjOn_image chart D).rightInvOn_invFunOn⟩

/-- RR-63-DC2-CONS: the second radial operator on the actual image
with two derivatives of field regularity. The same identity applies
to gamma, gamma-bar and the scalar on either source domain. -/
theorem rr63Dc2Cons_secondPullback_of_inverse
    {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hV : ∀ p ∈ D, 0 < partialV D r p)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hInv : ContDiffOn ℝ 2 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let F := fun q => f (Function.invFunOn chart D q)
    partialV B (partialV B F) (chart p) =
      rrDr2 (partialV D f p) (partialV D (partialV D f) p)
        (partialV D (partialV D r) p) (partialV D r p) := by
  intro chart B F
  have hB := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun q hq => (hV q hq).ne')
  have hF : ContDiffOn ℝ 2 F B := hf.comp hInv (surjOn_image chart D).mapsTo_invFunOn
  have hEq : EqOn (fun q => F (chart q)) f D :=
    fun q hq => congrArg f (hi.leftInvOn_invFunOn hq)
  exact bondiRadial_second_pullback hD hB hr hf hF hEq (fun q hq => (hV q hq).ne') hp

/-- Specialization to the compact epsilon image. -/
theorem rr63Dc2Cons_secondPullback {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcompact : IsCompact D)
    (hslices : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 2 f D)
    (hV : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ D) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let F := fun q => f (Function.invFunOn chart D q)
    partialV B (partialV B F) (chart p) =
      rrDr2 (partialV D f p) (partialV D (partialV D f) p)
        (partialV D (partialV D r) p) (partialV D r p) := by
  intro chart B F
  have hC := Gt36.gt36_compact_chart hD hcompact hslices hr hV
  exact rr63Dc2Cons_secondPullback_of_inverse hD (hr.of_le (by norm_num)) hf hV
    hC.1.injOn (hC.2.2.2.2.of_le (by norm_num)) hp

/-- RR-63-DC2-CONS: transfer the two outgoing jets of a background
field and its radius to the smaller comparison domain. The paired
Bondi point is still evaluated on the full background image. -/
theorem rr63Dc2Cons_backgroundSecondPullback
    {D E : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hED : E ⊆ D) (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (hcompact : IsCompact D)
    (hslices : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 2 f D)
    (hV : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ E) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let F := fun q => f (Function.invFunOn chart D q)
    partialV B (partialV B F) (chart p) =
      rrDr2 (partialV E f p) (partialV E (partialV E f) p)
        (partialV E (partialV E r) p) (partialV E r p) := by
  intro chart B F
  have hrd : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have restrictJets {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w D) :
      EqOn (partialV E w) (partialV D w) E ∧
      partialV E (partialV E w) p = partialV D (partialV D w) p := by
    have h1 : EqOn (partialV E w) (partialV D w) E :=
      fun q hq => Model2.partialV_subset hED hE hq
        (hw.differentiableOn (by norm_num) q (hED hq))
    exact ⟨h1,(partialV_congr h1 hp).trans
      (Model2.partialV_subset hED hE hp (differentiableWithinAt_partialV hw hD (hED hp)))⟩
  obtain ⟨hr₁,hr₂⟩ := restrictJets hrd
  obtain ⟨hf₁,hf₂⟩ := restrictJets hf
  rw [rr63Dc2Cons_secondPullback hD hcompact hslices hr hf hV (hED hp),
    hr₁ hp,hr₂,hf₁ hp,hf₂]

/-- A background field defined using a derivative can be represented
by its restriction before taking both outgoing comparison jets. -/
theorem rr63Dc2Cons_backgroundRepresentative
    {D E : Set (ℝ × ℝ)} {r f fE : ℝ × ℝ → ℝ}
    (hED : E ⊆ D) (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D) (hEq : EqOn fE f E)
    (hV : ∀ p ∈ D, 0 < partialV D r p)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hInv : ContDiffOn ℝ 2 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
    {p : ℝ × ℝ} (hp : p ∈ E) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let F := fun q => f (Function.invFunOn chart D q)
    partialV B (partialV B F) (chart p) =
      rrDr2 (partialV E fE p) (partialV E (partialV E fE) p)
        (partialV E (partialV E r) p) (partialV E r p) := by
  intro chart B F
  have restrictJets {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w D) :
      EqOn (partialV E w) (partialV D w) E ∧
      partialV E (partialV E w) p = partialV D (partialV D w) p := by
    have h1 : EqOn (partialV E w) (partialV D w) E :=
      fun q hq => Model2.partialV_subset hED hE hq
        (hw.differentiableOn (by norm_num) q (hED hq))
    exact ⟨h1,(partialV_congr h1 hp).trans
      (Model2.partialV_subset hED hE hp (differentiableWithinAt_partialV hw hD (hED hp)))⟩
  obtain ⟨hr₁,hr₂⟩ := restrictJets hr
  obtain ⟨hf₁,hf₂⟩ := restrictJets hf
  have hEq₁ : EqOn (partialV E fE) (partialV E f) E := fun _ hq => partialV_congr hEq hq
  rw [rr63Dc2Cons_secondPullback_of_inverse hD hr hf hV hi hInv (hED hp),
    hEq₁ hp,partialV_congr hEq₁ hp,hr₁ hp,hr₂,hf₁ hp,hf₂]

/-- The first radial derivative of the physical incoming scalar,
valid on the full image once the prescribed inverse has been proved. -/
theorem rr63Dc2Cons_nullPullback
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 phi D)
    (hV : ∀ p ∈ D, 0 < partialV D r p)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hInv : ContDiffOn ℝ 2 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let Gb := fun q => -2*partialU D r (inv q)
    let F := fun q => phi (inv q)
    let N := fun q => BondiConv2.bondiN B (Gb q) F q
    partialV B N (chart p) = partialV D (partialU D phi) p/partialV D r p := by
  intro chart B inv Gb F N
  have hMap : MapsTo inv B D := (surjOn_image chart D).mapsTo_invFunOn
  have hB := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun q hq => (hV q hq).ne')
  have hF : ContDiffOn ℝ 2 F B := hf.comp hInv hMap
  have hGb : ContDiffOn ℝ 1 Gb B :=
    (contDiffOn_const.mul (contDiffOn_partialU (n := 1) hr hD)).comp
      (hInv.of_le (by norm_num)) hMap
  have hN : ContDiffOn ℝ 1 N B :=
    (contDiffOn_partialU (n := 1) hF hB).sub
      ((contDiffOn_const.mul hGb).mul (contDiffOn_partialV (n := 1) hF hB))
  have heq : EqOn (fun q => N (chart q)) (partialU D phi) D := by
    intro q hq
    have hb : Gb (chart q) = -2*partialU D r q :=
      congrArg (fun z => -2*partialU D r z) (hi.leftInvOn_invFunOn hq)
    dsimp only [N]
    rw [hb]
    exact (bondiField_first_of_chart hD hi hq (hr.differentiableOn (by norm_num) q hq)
      (hV q hq).ne' (hF.differentiableOn (by norm_num) _ (mem_image_of_mem chart hq))).2.2
  have H := (Gt36.gt36_conversion_identities hD hp (hr.differentiableOn (by norm_num) p hp)
    (hN.differentiableOn (by norm_num) _ (mem_image_of_mem chart hp)) (hV p hp).ne').1
  rw [partialV_congr heq hp] at H
  exact H

/-- RR-63-DC2-CONS: the three second radial conversions and the
first radial derivative of the incoming scalar on a compact source
solution. The mixed derivatives use the source u-before-v ordering. -/
theorem rr63Dc2Cons_solutionPullbacks
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hc : IsCompact D) (hcl : D ⊆ closure (interior D))
    (hslices : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hV : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ D) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let gamma := fun q => O q/partialV D r q
    let G := fun q => gamma (inv q)
    let Gb := fun q => -2*partialU D r (inv q)
    let F := fun q => phi (inv q)
    let N := fun q => BondiConv2.bondiN B (Gb q) F q
    let P := partialV D r p
    let R₂ := partialV D (partialV D r) p
    partialV B (partialV B F) (chart p) =
      rrDr2 (partialV D phi p) (partialV D (partialV D phi) p) R₂ P ∧
    partialV B N (chart p) = partialU D (partialV D phi) p/P ∧
    partialV B (partialV B Gb) (chart p) =
      -2*rrDr2 (partialU D (partialV D r) p) (partialU D (partialV D (partialV D r)) p) R₂ P ∧
    partialV B (partialV B G) (chart p) =
      rrDr2 (partialV D gamma p) (partialV D (partialV D gamma) p) R₂ P := by
  intro chart B inv gamma G Gb F N P R₂
  have hr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 3 phi D := hs.2.2.2.2.1
  have hh := Gt36.gt36_forward_regularity hs hV
  have eF := rr63Dc2Cons_secondPullback hs.2.1 hc hslices hr (hf.of_le (by norm_num)) hV hp
  have eN := (bondi_oneN_on_compactImage hs.2.1 hc hslices hr hf hV).2 p hp
  have eG := rr63Dc2Cons_secondPullback hs.2.1 hc hslices hr
    (hh.2.1.of_le (by norm_num)) hV hp
  have hb : ContDiffOn ℝ 2 (fun q => -2*partialU D r q) D :=
    contDiffOn_const.mul (contDiffOn_partialU hr hs.2.1)
  have eGb := rr63Dc2Cons_secondPullback hs.2.1 hc hslices hr hb hV hp
  refine ⟨eF,eN.2.1.trans ?_,?_,eG⟩
  · rw [Calc.partialV_partialU_comm hs.2.1 hcl (hf.of_le (by norm_num)) hp]
  · have h₁ : EqOn (partialV D (fun q => -2*partialU D r q))
        (fun q => -2*partialV D (partialU D r) q) D := by
      intro q hq
      exact GT03.partialV_const_mul _ (hs.2.1 q hq)
        ((contDiffOn_partialU (n := 2) hr hs.2.1).differentiableOn (by norm_num) q hq)
    have h₂ := GT03.partialV_const_mul (-2) (hs.2.1 p hp)
      (differentiableWithinAt_partialV (contDiffOn_partialU (n := 2) hr hs.2.1) hs.2.1 hp)
    have hcomm : partialV D (partialV D (partialU D r)) p =
        partialU D (partialV D (partialV D r)) p :=
      Calc.iterate_partialV_partialU_comm hs.2.1 hcl 2 hr hp
    change partialV B (partialV B Gb) (chart p) = _ at eGb
    rw [eGb,h₁ hp,partialV_congr h₁ hp,h₂]
    dsimp only
    rw [Calc.partialV_partialU_comm hs.2.1 hcl (hr.of_le (by norm_num)) hp,hcomm,
      rr63F_radialSecond_scaling]

/-- The radius equation reduces the second radial gamma-bar derivative
to gamma and its first outgoing derivative. -/
theorem rr63Dc2Cons_gammabarRadiusEquation
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hcl : D ⊆ closure (interior D))
    (hV : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ D) :
    let g := fun q => O q/partialV D r q
    (-2*rrDr2 (partialU D (partialV D r) p) (partialU D (partialV D (partialV D r)) p)
      (partialV D (partialV D r) p) (partialV D r p)) =
      -L*(g p+r p*partialV D g p/partialV D r p) := by
  intro g
  have hr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hO : ContDiffOn ℝ 1 O D := hs.2.2.1.of_le (by norm_num)
  have h₁ : EqOn (partialU D (partialV D r)) (fun q => (L/2)*(O q*r q)) D := by
    intro q hq
    linarith only [(hs.2.2.2.2.2.2 q hq).2.1]
  have hcomm := Calc.partialV_partialU_comm hs.2.1 hcl
    (contDiffOn_partialV (n := 2) hr hs.2.1) hp
  have h₂ : partialU D (partialV D (partialV D r)) p =
      (L/2)*(partialV D O p*r p+O p*partialV D r p) := by
    have dO := hO.differentiableOn (by norm_num) p hp
    have dr := hr.differentiableOn (by norm_num) p hp
    have hMul : partialV D (fun q => (L/2)*(O q*r q)) p =
        (L/2)*partialV D (fun q => O q*r q) p :=
      GT03.partialV_const_mul _ (hs.2.1 p hp) (dO.mul dr)
    rw [← hcomm,partialV_congr h₁ hp,hMul,partialV_mul (hs.2.1 p hp) dO dr]
  have hP := (hV p hp).ne'
  have hdg : partialV D g p =
      (partialV D O p*partialV D r p-O p*partialV D (partialV D r) p)/(partialV D r p)^2 :=
    Cont180.partialV_div' (hs.2.1 p hp) hP (hO.differentiableOn (by norm_num) p hp)
      (differentiableWithinAt_partialV (hr.of_le (by norm_num)) hs.2.1 hp)
  rw [h₁ hp,h₂,hdg]
  dsimp [g,rrDr2]
  field_simp <;> ring

/-- The full-image background gamma-bar second jet is evaluated with
the radius equation on the comparison region. -/
theorem rr63Dc2Cons_backgroundGammabar
    {D E : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi) (hsub : E ⊆ D)
    (hE : UniqueDiffOn ℝ E) (hcl : E ⊆ closure (interior E))
    (hVB : ∀ p ∈ D, 0 < partialV D r p) (hV : ∀ p ∈ E, 0 < partialV E r p)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hInv : ContDiffOn ℝ 2 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
    {p : ℝ × ℝ} (hp : p ∈ E) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let Gb := fun q => -2*partialU D r (Function.invFunOn chart D q)
    let g := fun q => O q/partialV E r q
    partialV B (partialV B Gb) (chart p) = -L*(g p+r p*partialV E g p/partialV E r p) := by
  intro chart B Gb g
  have hres := Model2.isDoubleNullSolution_mono hs hsub hE
  have hrB : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr : ContDiffOn ℝ 3 r E := hrB.mono hsub
  have hGb : ContDiffOn ℝ 2 (fun q => -2*partialU D r q) D :=
    contDiffOn_const.mul (contDiffOn_partialU hrB hs.2.1)
  have hEq : EqOn (fun q => -2*partialU E r q) (fun q => -2*partialU D r q) E := by
    intro q hq
    dsimp only
    rw [Model2.partialU_subset hsub hE hq (hrB.differentiableOn (by norm_num) q (hsub hq))]
  have hG := rr63Dc2Cons_backgroundRepresentative hsub hs.2.1 hE (hrB.of_le (by norm_num))
    hGb hEq hVB hi hInv hp
  have h₁ : EqOn (partialV E (fun q => -2*partialU E r q))
      (fun q => -2*partialV E (partialU E r) q) E := by
    intro q hq
    exact GT03.partialV_const_mul _ (hE q hq)
      ((contDiffOn_partialU (n := 2) hr hE).differentiableOn (by norm_num) q hq)
  have h₂ := GT03.partialV_const_mul (-2) (hE p hp)
    (differentiableWithinAt_partialV (contDiffOn_partialU (n := 2) hr hE) hE hp)
  have hcomm : partialV E (partialV E (partialU E r)) p =
      partialU E (partialV E (partialV E r)) p :=
    Calc.iterate_partialV_partialU_comm hE hcl 2 hr hp
  change partialV B (partialV B Gb) (chart p) = _ at hG
  rw [hG,h₁ hp,partialV_congr h₁ hp,h₂]
  dsimp only
  rw [Calc.partialV_partialU_comm hE hcl (hr.of_le (by norm_num)) hp,hcomm,
    rr63F_radialSecond_scaling]
  exact rr63Dc2Cons_gammabarRadiusEquation hres hcl hV hp

/-- RR-63-F: comparison-image field values and first jets agree with
the corresponding jets on the full image. The inverse functions
agree on the smaller image because the full chart is injective. -/
theorem rr63F_bondiImageRestriction
    {D E : Set (ℝ × ℝ)} {r f fE : ℝ × ℝ → ℝ}
    (hED : E ⊆ D) (hE : UniqueDiffOn ℝ E)
    (hr : DifferentiableOn ℝ r E) (hV : ∀ p ∈ E, 0 < partialV E r p)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hInv : ContDiffOn ℝ 1 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
    (hf : ContDiffOn ℝ 1 f D) (hEq : EqOn fE f E)
    {p : ℝ × ℝ} (hp : p ∈ E) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let BE := chart '' E
    let F := fun q => f (Function.invFunOn chart D q)
    let FE := fun q => fE (Function.invFunOn chart E q)
    FE (chart p) = F (chart p) ∧
      partialV BE FE (chart p) = partialV B F (chart p) ∧
      partialU BE FE (chart p) = partialU B F (chart p) := by
  intro chart B BE F FE
  have hBe : UniqueDiffOn ℝ BE :=
    bondiImage_uniqueDiffOn hE hr (fun p hp => (hV p hp).ne')
  have hSub : BE ⊆ B := image_mono hED
  have hF : ContDiffOn ℝ 1 F B := hf.comp hInv (surjOn_image chart D).mapsTo_invFunOn
  have hFields : EqOn FE F BE := by
    rintro q ⟨z,hz,rfl⟩
    dsimp only [FE,F]
    rw [(hi.mono hED).leftInvOn_invFunOn hz,hi.leftInvOn_invFunOn (hED hz)]
    exact hEq hz
  have hpE := mem_image_of_mem chart hp
  have hd := hF.differentiableOn (by norm_num) _ (hSub hpE)
  exact ⟨hFields hpE,(partialV_congr hFields hpE).trans
    (Model2.partialV_subset hSub hBe hpE hd),
    (partialU_congr hFields hpE).trans (Model2.partialU_subset hSub hBe hpE hd)⟩

end CriticalCollapse.RrChainB
