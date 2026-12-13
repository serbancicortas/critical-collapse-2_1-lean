module

public import CriticalCollapse.Proofs.NonColl.SharedRadialInterval
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.BdBondi.Identities

@[expose] public section

namespace CriticalCollapse.NonColl

open Set BnChainB DoubleNull Model2
open scoped ContDiff

/-- Graph nodes BN-05e and P:main-noncollapsing-proposition (BNASM-CLOSE
§5.1, manuscript L.896–897). On a closed cone interval a positive outgoing
radius derivative gives the area-radius datum and identifies its first two
within-domain derivatives with the Bondi conversion expressions. The
derivatives on the right are taken on the given spacetime domain, including
at the ends of the cone interval. -/
theorem incomingConeBondiJetIdentities
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {u l h : ℝ}
    (hlh : l < h) (hD : UniqueDiffOn ℝ D)
    (hSlice : MapsTo (fun v => (u,v)) (Icc l h) D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hpos : ∀ v ∈ Icc l h, 0 < partialV D r (u,v)) :
    let R := fun v => r (u,v)
    let J := Icc (R l) (R h)
    let f := coneDatum u l h r φ
    let dr := BdBondi.radial D r φ
    StrictMonoOn R (Icc l h) ∧ BijOn R (Icc l h) J ∧
    ContDiffOn ℝ 2 f J ∧
    ∀ v ∈ Icc l h,
      f (R v) = φ (u,v) ∧
      iteratedDerivWithin 1 f J (R v) = dr (u,v) ∧
      iteratedDerivWithin 2 f J (R v) = BdBondi.radial D r dr (u,v) := by
  intro R J f dr
  let I := Icc l h
  let P := fun v : ℝ => (u,v)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlh
  have hP : ContDiff ℝ 3 P := contDiff_const.prodMk contDiff_id
  have hR : ContDiffOn ℝ 3 R I := hr.comp hP.contDiffOn hSlice
  have hφI : ContDiffOn ℝ 2 (φ ∘ P) I :=
    hφ.comp (hP.of_le (by norm_num)).contDiffOn hSlice
  have hRd (v : ℝ) (hv : v ∈ I) : HasDerivWithinAt R (partialV D r (u,v)) I v :=
    Bnc181.hasDerivWithinAt_slice_v
      ((hr _ (hSlice hv)).differentiableWithinAt (by norm_num)) hSlice
  have hRg : IsIncrDiffeoOn 3 R (Function.invFunOn R I) I (R '' I) := by
    apply isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      ⟨l, ⟨le_rfl,hlh.le⟩, h, ⟨hlh.le,le_rfl⟩, hlh.ne⟩ hR (by norm_num)
    intro v hv
    rw [(hRd v hv).derivWithin (hI v hv)]
    exact hpos v hv
  have hImage : R '' I = J :=
    hR.continuousOn.image_Icc_of_monotoneOn hlh.le hRg.strictMonoOn.monotoneOn
  rw [hImage] at hRg
  have hBij : BijOn R I J := by
    rw [← hImage]
    exact ⟨mapsTo_image _ _,hRg.strictMonoOn.injOn,surjOn_image _ _⟩
  have hJ : UniqueDiffOn ℝ J :=
    uniqueDiffOn_Icc (hRg.strictMonoOn ⟨le_rfl,hlh.le⟩ ⟨hlh.le,le_rfl⟩ hlh)
  have hf : ContDiffOn ℝ 2 f J :=
    hφI.comp (hRg.contDiffOn_inv.of_le (by norm_num)) hRg.mapsTo_inv
  have hValue (v : ℝ) (hv : v ∈ I) : f (R v) = φ (u,v) := by
    change φ (u,Function.invFunOn R I (R v)) = φ (u,v)
    rw [hBij.invOn_invFunOn.1 hv]
  have hTransfer {F : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {v : ℝ} (hv : v ∈ I)
      (hF : DifferentiableWithinAt ℝ F J (R v))
      (hg : DifferentiableWithinAt ℝ g D (u,v))
      (hEq : ∀ x ∈ I, F (R x) = g (u,x)) :
      derivWithin F J (R v) = partialV D g (u,v) / partialV D r (u,v) := by
    have hgSlice := Bnc181.hasDerivWithinAt_slice_v hg hSlice
    have hCompose := hF.hasDerivWithinAt.comp v (hRd v hv) hBij.mapsTo
    have hCompose' := hCompose.congr_of_mem (fun x hx => (hEq x hx).symm) hv
    have hEq' := (hCompose'.derivWithin (hI v hv)).symm.trans
      (hgSlice.derivWithin (hI v hv))
    exact (eq_div_iff (hpos v hv).ne').mpr hEq'
  have hFirst (v : ℝ) (hv : v ∈ I) : derivWithin f J (R v) = dr (u,v) :=
    hTransfer hv (hf.differentiableOn (by norm_num) _ (hBij.mapsTo hv))
      (hφ.differentiableOn (by norm_num) _ (hSlice hv)) hValue
  have hdφ := DoubleNull.contDiffOn_partialV (n := 1) hφ hD
  have hdr := DoubleNull.contDiffOn_partialV (n := 1) (hr.of_le (by norm_num)) hD
  refine ⟨hRg.strictMonoOn,hBij,hf,fun v hv => ⟨hValue v hv,?_,?_⟩⟩
  · simpa only [iteratedDerivWithin_one] using hFirst v hv
  · have hg : DifferentiableWithinAt ℝ dr D (u,v) := by
      have hNumer := hdφ.differentiableOn (by norm_num) _ (hSlice hv)
      have hDenom := hdr.differentiableOn (by norm_num) _ (hSlice hv)
      change DifferentiableWithinAt ℝ
        (fun q => partialV D φ q / partialV D r q) D (u,v)
      simp only [div_eq_mul_inv]
      exact hNumer.mul (hDenom.inv (hpos v hv).ne')
    have hfd := (hf.derivWithin (m := 1) hJ (by norm_num)).differentiableOn (by norm_num)
    have hSecond := hTransfer hv (hfd _ (hBij.mapsTo hv)) hg hFirst
    change iteratedDerivWithin (1 + 1) f J (R v) = partialV D dr (u,v) / partialV D r (u,v)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact hSecond

/-- Graph node P:main-noncollapsing-proposition, incoming comparison
(manuscript L.2399 and BNASM-CLOSE §5). The full BN-05e conclusion on
the retained cone implies the pointwise same-radius bounds for the
scalar and the first two Bondi derivatives in the actual double-null
domains. The exterior radius difference guarantees the existence of
the background comparison point, even at the retained endpoint. -/
theorem mainNoncollapsingProposition_equalRadiusOnCIn_of_inputs
    {u c η a₀ V₀ Vsharp εgeom : ℝ}
    {D₀ : Set (ℝ × ℝ)} {D : ℝ → Set (ℝ × ℝ)}
    {r₀ φ₀ : ℝ × ℝ → ℝ} {r φ : ℝ → ℝ × ℝ → ℝ}
    {centre : ℝ → ℝ} {comparison : ℝ → ℝ → ℝ}
    (hu : u < 0) (ha₀ : a₀ < 0) (hsharp : Vsharp ∈ Ioo (0 : ℝ) V₀)
    (hεgeom : 0 < εgeom)
    (hD₀ : UniqueDiffOn ℝ D₀) (hr₀ : ContDiffOn ℝ 3 r₀ D₀)
    (hφ₀ : ContDiffOn ℝ 2 φ₀ D₀)
    (hSlice₀ : MapsTo (fun v => (u,v)) (Icc a₀ V₀) D₀)
    (hSlope₀ : ∀ v ∈ Icc a₀ V₀, 0 < partialV D₀ r₀ (u,v))
    (hZero₀ : r₀ (u,a₀) = 0)
    (hCones : ∀ ε ∈ Ioo (0 : ℝ) εgeom,
      let x := comparison ε Vsharp
      centre ε < x ∧ UniqueDiffOn ℝ (D ε) ∧
      ContDiffOn ℝ 3 (r ε) (D ε) ∧ ContDiffOn ℝ 2 (φ ε) (D ε) ∧
      MapsTo (fun v => (u,v)) (Icc (centre ε) x) (D ε) ∧
      (∀ v ∈ Icc (centre ε) x, 0 < partialV (D ε) (r ε) (u,v)) ∧
      r ε (u,centre ε) = 0)
    (hBN05e : ∃ εDiff > 0, ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) εDiff,
      let x := comparison ε Vsharp
      let J := Icc 0 (r ε (u,x))
      let f := coneDatum u (centre ε) x (r ε) (φ ε)
      let f₀ := coneDatum u a₀ V₀ r₀ φ₀
      (∀ i ≤ 2, ∀ ρ ∈ J,
        |iteratedDerivWithin i f J ρ -
          iteratedDerivWithin i f₀ (Icc 0 (r₀ (u,V₀))) ρ| ≤ C*ε) ∧
      ∀ w ∈ Icc 0 Vsharp,
        |r ε (u,comparison ε w) - r₀ (u,w)| ≤ C*ε*|u|^(c^2+2-2*η)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      let x := comparison ε Vsharp
      let dr := BdBondi.radial (D ε) (r ε)
      let dr₀ := BdBondi.radial D₀ r₀
      r ε (u,x) < r₀ (u,V₀) ∧
      (∀ v ∈ Icc (centre ε) x, ∃! v₀, v₀ ∈ Icc a₀ V₀ ∧ r ε (u,v) = r₀ (u,v₀)) ∧
      ∀ v ∈ Icc (centre ε) x, ∀ v₀ ∈ Icc a₀ V₀, r ε (u,v) = r₀ (u,v₀) →
        |φ ε (u,v) - φ₀ (u,v₀)| ≤ C*ε ∧
        |dr (φ ε) (u,v) - dr₀ φ₀ (u,v₀)| ≤ C*ε ∧
        |dr (dr (φ ε)) (u,v) - dr₀ (dr₀ φ₀) (u,v₀)| ≤ C*ε := by
  have ha₀V : a₀ < V₀ := ha₀.trans (hsharp.1.trans hsharp.2)
  obtain ⟨hMono₀,hBij₀,_,hJet₀⟩ :=
    incomingConeBondiJetIdentities ha₀V hD₀ hSlice₀ hr₀ hφ₀ hSlope₀
  simp only [hZero₀] at hBij₀ hJet₀
  have hGap : 0 < r₀ (u,V₀) - r₀ (u,Vsharp) :=
    sub_pos.mpr (hMono₀ ⟨ha₀.le.trans hsharp.1.le,hsharp.2.le⟩
      ⟨ha₀V.le,le_rfl⟩ hsharp.2)
  obtain ⟨εDiff,hεDiff,C,hC,hCompare⟩ := hBN05e
  let W := |u|^(c^2+2-2*η)
  have hCW : 0 < C*W := mul_pos hC (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
  let ε₀ := min εgeom (min εDiff ((r₀ (u,V₀) - r₀ (u,Vsharp))/(C*W)))
  refine ⟨ε₀,lt_min hεgeom (lt_min hεDiff (div_pos hGap hCW)),C,hC,?_⟩
  intro ε hε x dr dr₀
  have hg : ε ∈ Ioo (0 : ℝ) εgeom := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hd : ε ∈ Ioo (0 : ℝ) εDiff :=
    ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨hx,hD,hr,hφ,hSlice,hSlope,hZero⟩ := hCones ε hg
  obtain ⟨_,hBij,_,hJet⟩ := incomingConeBondiJetIdentities hx hD hSlice hr hφ hSlope
  simp only [hZero] at hBij hJet
  have hError := (hCompare ε hd).2 Vsharp ⟨hsharp.1.le,le_rfl⟩
  have hE : ε * (C*W) < r₀ (u,V₀) - r₀ (u,Vsharp) :=
    (lt_div_iff₀ hCW).mp (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hEnd : r ε (u,x) < r₀ (u,V₀) := by
    have hBound : r ε (u,x) - r₀ (u,Vsharp) ≤ ε*(C*W) := by
      calc
        _ ≤ C*ε*W := (le_abs_self _).trans hError
        _ = ε*(C*W) := by ring
    linarith only [hBound,hE]
  refine ⟨hEnd,?_,?_⟩
  · intro v hv
    have hρ := hBij.mapsTo hv
    obtain ⟨v₀,hv₀,heq⟩ := hBij₀.surjOn ⟨hρ.1,hρ.2.trans hEnd.le⟩
    exact ⟨v₀,⟨hv₀,heq.symm⟩,fun w hw => hBij₀.injOn hw.1 hv₀ (hw.2.symm.trans heq.symm)⟩
  · intro v hv v₀ hv₀ heq
    have hρ := hBij.mapsTo hv
    have ⟨hp,hp₁,hp₂⟩ := hJet v hv
    have ⟨hb,hb₁,hb₂⟩ := hJet₀ v₀ hv₀
    have hAt (i : ℕ) (hi : i ≤ 2) := (hCompare ε hd).1 i hi (r ε (u,v)) hρ
    refine ⟨?_,?_,?_⟩
    · rw [← hp, ← hb, ← heq]
      simpa only [iteratedDerivWithin_zero] using hAt 0 (by decide)
    · dsimp only [dr, dr₀]
      rw [← hp₁, ← hb₁, ← heq]
      exact hAt 1 (by decide)
    · dsimp only [dr, dr₀]
      rw [← hp₂, ← hb₂, ← heq]
      exact hAt 2 (by decide)

end CriticalCollapse.NonColl
