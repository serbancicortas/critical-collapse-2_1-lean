module

public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Gt36.BondiInverse
public import CriticalCollapse.Proofs.BondiConv2.Null
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Calc DoubleNull
open scoped ContDiff

/-- Graph nodes RIE-BC3/RIE-B01 (RIEPS-CLOSE §5.2): the actual epsilon
region is compact and has interval vertical slices. Neither fact requires
a chart extension beyond the retained boundary. -/
theorem epsilonRegion_compact_slices (uIn uE c Lambda eps : ℝ) :
    IsCompact (NCData.regionIEps uIn uE c Lambda eps) ∧
    ∀ u : ℝ, ({v : ℝ | (u,v) ∈ NCData.regionIEps uIn uE c Lambda eps}).OrdConnected := by
  have hq : 0 ≤ 1 + NCData.alphaEps c eps / (NCData.cEps c eps)^(2 : ℕ) := by
    unfold NCData.alphaEps
    positivity
  have hc : Continuous (NCData.vCurveEps c Lambda eps) := by
    unfold NCData.vCurveEps
    exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hq))
  have hclosed : IsClosed (NCData.regionIEps uIn uE c Lambda eps) := by
    convert (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd (hc.comp continuous_fst)))) using 1
    ext p
    simp only [NCData.regionIEps, mem_ofPred_eq, mem_inter_iff, Function.comp_apply]
    tauto
  have hneg (u : ℝ) : NCData.vCurveEps c Lambda eps u ≤ 0 := by
    unfold NCData.vCurveEps
    have h4 : 0 ≤ (4 : ℝ)^(NCData.zEps c eps) := Real.rpow_nonneg (by norm_num) _
    have hL : 0 ≤ |Lambda|^((1 / (NCData.cEps c eps)^(2 : ℕ)) : ℝ) :=
      Real.rpow_nonneg (abs_nonneg _) _
    have hu : 0 ≤ |u|^((1 + NCData.alphaEps c eps / (NCData.cEps c eps)^(2 : ℕ)) : ℝ) :=
      Real.rpow_nonneg (abs_nonneg _) _
    change -((4 : ℝ)^(NCData.zEps c eps)) *
      |Lambda|^((1 / (NCData.cEps c eps)^(2 : ℕ)) : ℝ) *
      |u|^((1 + NCData.alphaEps c eps / (NCData.cEps c eps)^(2 : ℕ)) : ℝ) ≤ 0
    simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg (mul_nonneg h4 hL) hu)
  refine ⟨(isCompact_Icc (a := (uIn,uIn)) (b := (uE,0))).of_isClosed_subset hclosed ?_, ?_⟩
  · intro p hp
    exact ⟨⟨hp.1, hp.1.trans hp.2.2.1⟩, ⟨hp.2.1, hp.2.2.2.trans (hneg p.1)⟩⟩
  · intro u
    by_cases h : uIn ≤ u ∧ u ≤ uE
    · have he : {v : ℝ | (u,v) ∈ NCData.regionIEps uIn uE c Lambda eps} =
          Icc u (NCData.vCurveEps c Lambda eps u) := by
        ext v
        simp [NCData.regionIEps, h.1, h.2]
      rw [he]
      exact ordConnected_Icc
    · have he : {v : ℝ | (u,v) ∈ NCData.regionIEps uIn uE c Lambda eps} = ∅ := by
        ext v
        simp only [NCData.regionIEps, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        tauto
      rw [he]
      exact ordConnected_empty

/-- Graph node RIE-B01 (RIEPS-CLOSE §5.4; arXiv v1 L.954–955): the
literal inverse-chart field has the stated radial and ingoing-null
derivatives. Injectivity and classical differentiability are coordinate
typing inputs here; the solution specialization below proves them. -/
theorem bondiField_first_of_chart {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hi : InjOn (Gt36.bondiMap r) D)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : DifferentiableWithinAt ℝ r D p)
    (hv : partialV D r p ≠ 0)
    (hf : DifferentiableWithinAt ℝ
      (fun q => f (Function.invFunOn (Gt36.bondiMap r) D q))
      (Gt36.bondiMap r '' D) (Gt36.bondiMap r p)) :
    let B := Gt36.bondiMap r '' D
    let F := fun q => f (Function.invFunOn (Gt36.bondiMap r) D q)
    F (Gt36.bondiMap r p) = f p ∧
    partialV B F (Gt36.bondiMap r p) = partialV D f p / partialV D r p ∧
    BondiConv2.bondiN B (-2 * partialU D r p) F (Gt36.bondiMap r p) =
      partialU D f p := by
  have he : EqOn (fun q => f (Function.invFunOn (Gt36.bondiMap r) D
      (Gt36.bondiMap r q))) f D := fun q hq =>
    congrArg f (hi.leftInvOn_invFunOn hq)
  have h := Gt36.gt36_conversion_identities hD hp hr hf hv
  rw [Calc.partialV_congr he hp, Calc.partialU_congr he hp] at h
  exact ⟨he hp, h.1, h.2⟩

/-- Graph nodes RIE-BC3/RIE-B01 (RIEPS-CLOSE §5.2–5.4): a classical
solution on a compact interval-slice domain provides the genuine Bondi
inverse and C2 fields. The first radial scalar/gamma derivatives, n-scalar
derivative and radial gammabar derivative are their exact double-null
representatives. In particular D gammabar = -Lambda gamma r follows from
the radius equation, including at the centre. -/
theorem bondiFields_first_of_solution {D : Set (ℝ × ℝ)} {Lambda : ℝ}
    {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hcompact : IsCompact D) (hclosure : D ⊆ closure (interior D))
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let g := fun p => O p / partialV D r p
    let gb := fun p => -2 * partialU D r p
    let phiB := fun q => phi (inv q)
    let gB := fun q => g (inv q)
    let gbB := fun q => gb (inv q)
    BijOn chart D B ∧
    ContDiffOn ℝ 3 inv B ∧
    ContDiffOn ℝ 2 phiB B ∧ ContDiffOn ℝ 2 gB B ∧ ContDiffOn ℝ 2 gbB B ∧
    ∀ p ∈ D,
      phiB (chart p) = phi p ∧ gB (chart p) = g p ∧ gbB (chart p) = gb p ∧
      partialV B phiB (chart p) = partialV D phi p / partialV D r p ∧
      BondiConv2.bondiN B (gbB (chart p)) phiB (chart p) = partialU D phi p ∧
      partialV B gB (chart p) = partialV D g p / partialV D r p ∧
      partialV B gbB (chart p) = -Lambda * g p * r p := by
  have hc := Gt36.gt36_compact_chart hs.2.1 hcompact hsections hs.2.2.2.1 hv
  have hf := Gt36.gt36_forward_regularity hs hv
  have hmap := (surjOn_image (Gt36.bondiMap r) D).mapsTo_invFunOn
  have hi2 : ContDiffOn ℝ 2 (Function.invFunOn (Gt36.bondiMap r) D)
      (Gt36.bondiMap r '' D) := hc.2.2.2.2.of_le (by norm_num)
  have hpB := hs.2.2.2.2.1.comp hi2 hmap
  have hgB := hf.2.1.comp hi2 hmap
  have hbB := hf.2.2.1.comp hi2 hmap
  refine ⟨hc.1, hc.2.2.2.2, hpB, hgB, hbB, ?_⟩
  intro p hp
  have hpimage := mem_image_of_mem (Gt36.bondiMap r) hp
  have hr := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have hphi := bondiField_first_of_chart hs.2.1 hc.1.injOn hp hr (hv p hp).ne'
    (hpB.differentiableOn (by norm_num) _ hpimage)
  have hgamma := bondiField_first_of_chart hs.2.1 hc.1.injOn hp hr (hv p hp).ne'
    (hgB.differentiableOn (by norm_num) _ hpimage)
  have hbar := bondiField_first_of_chart hs.2.1 hc.1.injOn hp hr (hv p hp).ne'
    (hbB.differentiableOn (by norm_num) _ hpimage)
  refine ⟨hphi.1, hgamma.1, hbar.1, hphi.2.1, ?_, hgamma.2.1, ?_⟩
  · change BondiConv2.bondiN (Gt36.bondiMap r '' D)
      (Gt36.bondiGammabar D r (Function.invFunOn (Gt36.bondiMap r) D
        (Gt36.bondiMap r p))) _ _ = _
    have hbval : Gt36.bondiGammabar D r
        (Function.invFunOn (Gt36.bondiMap r) D (Gt36.bondiMap r p)) =
        -2 * partialU D r p := hbar.1
    rw [hbval]
    exact hphi.2.2
  · change partialV (Gt36.bondiMap r '' D)
      (fun q => Gt36.bondiGammabar D r (Function.invFunOn (Gt36.bondiMap r) D q))
      (Gt36.bondiMap r p) = _
    rw [hbar.2.1]
    change partialV D (fun q => -2 * partialU D r q) p / partialV D r p = _
    rw [GT03.partialV_const_mul _ (hs.2.1 p hp)
      ((contDiffOn_partialU hs.2.1 hs.2.2.2.1).differentiableOn (by norm_num) p hp)]
    rw [Calc.partialV_partialU_comm hs.2.1 hclosure (hs.2.2.2.1.of_le (by norm_num)) hp]
    have he := (hs.2.2.2.2.2.2 p hp).2.1
    have hradius : partialU D (partialV D r) p = Lambda / 2 * O p * r p := by
      linarith only [he]
    rw [hradius]
    dsimp only [Gt36.bondiGamma]
    ring

end CriticalCollapse.RiEps
