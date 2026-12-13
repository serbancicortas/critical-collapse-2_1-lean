module

public import CriticalCollapse.Proofs.P66ExtA.FullIntegralCutoff
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone
public import CriticalCollapse.Proofs.P66ExtA.ExteriorAssembly

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 DoubleNull Elem NCData Rrx294

set_option autoImplicit false

/-- Graph nodes P66-JAC and EXT-RECT (TeX L.2686 and L.2779):
the comparison chart built from the one-dimensional radius trace agrees
with the native chart built from the ambient frozen derivative. The
coincidence covers the entire two-sided outgoing interval and both
endpoints, so both constructions select the same inverse. -/
theorem exteriorComparisonCoordinate_eq_native
    {n : ℕ} (hn : 4 ≤ n) {a V₀ ε Λ : ℝ} {Ω r : ℝ × ℝ → ℝ}
    (hV₀ : 0 < V₀) (hb : uEps ε ∈ Ico a 0)
    (hSeam : b0VGamma n (uEps ε) ≤ epsilonVSeam n (b0c n) Λ ε)
    (hr : ContDiffOn ℝ 4 r (b0P n a V₀)) :
    let b := uEps ε
    let S := epsilonVSeam n (b0c n) Λ ε
    let I := Icc S V₀
    let F := tildeV ε (b0c n ^ (2 : ℕ)) |b|
      (fun v => Ω (b,v) / partialV (b0P n a V₀) r (b,v))
    let G := tildeV ε (b0c n ^ (2 : ℕ)) |b|
      (fun v => Ω (b,v) / derivWithin (fun z => r (b,z)) I v)
    EqOn G F I ∧
    (InjOn F I → EqOn (Function.invFunOn G I) (Function.invFunOn F I) (F '' I)) := by
  intro b S I F G
  have hNeg : S ≤ 0 := neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (hNeg.trans_lt hV₀)
  have hMap : MapsTo (fun v => (b,v)) I (b0P n a V₀) :=
    fun _ hv => ⟨hb.1,hb.2,hSeam.trans hv.1,hv.2⟩
  have hSlice := sourceSlice_partialV_jets (CovRootA.uniqueDiffOn_b0P hn hV₀)
    hI hMap hr 1 (by norm_num)
  have hEq : EqOn G F I := by
    intro z hz
    unfold G F tildeV
    apply intervalIntegral.integral_congr
    intro v hv
    have hvI := uIcc_subset_Icc (show (0 : ℝ) ∈ I from ⟨hNeg,hV₀.le⟩) hz hv
    have he := hSlice v hvI
    simp only [iteratedDerivWithin_one, Function.iterate_one] at he
    dsimp only
    rw [he]
  refine ⟨hEq,?_⟩
  intro hFInj y hy
  have hGInj : InjOn G I := by
    intro v hv w hw h
    exact hFInj hv hw (by simpa only [hEq hv,hEq hw] using h)
  obtain ⟨v,hv,rfl⟩ := hy
  rw [← hEq hv, hGInj.leftInvOn_invFunOn hv, hEq hv, hFInj.leftInvOn_invFunOn hv]

/-- P66-JAC and EXT-RECT on the actual sector of Definition 6.2
(TeX L.2686 and L.2779). The source seam supplies the entire comparison
interval in the finite background domain. In particular, both expressions
give the same natural exterior endpoint before any comparison cutoff. -/
theorem exteriorComparisonCoordinate_on_prescribed_background
    (n : ℕ) (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ δ > 0,
      ∀ (a V₀ ε : ℝ) (Ω r : ℝ × ℝ → ℝ),
      a < 0 → |a| ≤ U → 0 < V₀ → 0 < ε → ε ≤ δ → a < uEps ε →
      ContDiffOn ℝ 4 r (b0P n a V₀) →
      let b := uEps ε
      let S := b0Vchart n (vCurveEps (b0c n) Λ ε b)
      let I := Icc S V₀
      let F := tildeV ε (b0c n ^ (2 : ℕ)) |b|
        (fun v => Ω (b,v) / partialV (b0P n a V₀) r (b,v))
      let G := tildeV ε (b0c n ^ (2 : ℕ)) |b|
        (fun v => Ω (b,v) / derivWithin (fun z => r (b,z)) I v)
      G S = F S ∧ G V₀ = F V₀ ∧ EqOn G F I ∧
      (InjOn F I → EqOn (Function.invFunOn G I) (Function.invFunOn F I) (F '' I)) := by
  obtain ⟨U,hU,δ,hδ,_,hSeam⟩ := RrChainD.strip2G_sourceSeamBetween n hn hΛ
  refine ⟨U,hU,δ,hδ,?_⟩
  intro a V₀ ε Ω r ha haU hV₀ hε hεδ hab hr b S I F G
  have hB : b ∈ Ico a 0 := ⟨hab.le,uEps_neg hε⟩
  have hS : b0VGamma n b < S := (hSeam a ha haU ε hε hεδ hab).2.2.2.1
  have hS0 : S ≤ 0 := neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨hEq,hInv⟩ := exteriorComparisonCoordinate_eq_native hn hV₀ hB hS.le hr
  have hSV : S ≤ V₀ := hS0.trans hV₀.le
  exact ⟨hEq ⟨le_rfl,hSV⟩,hEq ⟨hSV,le_rfl⟩,hEq,hInv⟩

/-- Graph nodes P66-JAC and EXT-RECT. Equal coordinate
formulas on the closed source interval give the same diffeomorphism
properties and inverse derivatives on their shared image. In
particular, the lapse transformation has the same within-coordinate
Jacobian on either chart. -/
theorem exteriorComparisonCoordinate_transfer_diffeomorphism
    {k : ℕ} {I J : Set ℝ} {F G : ℝ → ℝ}
    (hEq : EqOn G F I)
    (hF : IsIncrDiffeoOn k F (Function.invFunOn F I) I J) :
    IsIncrDiffeoOn k G (Function.invFunOn G I) I J ∧
      ∀ j : ℕ, EqOn (iteratedDerivWithin j (Function.invFunOn G I) J)
        (iteratedDerivWithin j (Function.invFunOn F I) J) J := by
  have hMono : StrictMonoOn G I := by
    intro x hx y hy hxy
    rw [hEq hx,hEq hy]
    exact hF.strictMonoOn hx hy hxy
  have hInv : EqOn (Function.invFunOn G I) (Function.invFunOn F I) J := by
    intro y hy
    have hx := hF.mapsTo_inv hy
    calc
      _ = Function.invFunOn G I (G (Function.invFunOn F I y)) := by
        rw [hEq hx,hF.rightInvOn hy]
      _ = _ := hMono.injOn.leftInvOn_invFunOn hx
  refine ⟨⟨hF.ordConnected,hF.ordConnected',hF.nontrivial,?_,?_,?_,?_,
    hF.contDiffOn.congr hEq,hF.contDiffOn_inv.congr hInv,hMono⟩,?_⟩
  · intro x hx
    exact hEq hx ▸ hF.mapsTo hx
  · intro y hy
    exact hInv hy ▸ hF.mapsTo_inv hy
  · exact hMono.injOn.leftInvOn_invFunOn
  · intro y hy
    rw [hInv hy,hEq (hF.mapsTo_inv hy),hF.rightInvOn hy]
  · intro j y hy
    exact iteratedDerivWithin_congr hInv hy

/-- EXT-BD2 (EXTE-CLOSE §§5.2–5.3): passing from a common
rectangle to the full chart preserves the within-radius jets at each
common label. The inverse functions are compared only on the smaller
actual radial image, including its endpoints. -/
theorem exteriorBondiRadialAt_eq_of_slice_restriction
    {D E : Set (ℝ × ℝ)} {r r' f g : ℝ × ℝ → ℝ} {u l w : ℝ} {k : ℕ}
    (hInterval : BondiConv2.fixedUSlice D u = Icc l w)
    (hlw : l < w)
    (hSub : BondiConv2.fixedUSlice D u ⊆ BondiConv2.fixedUSlice E u)
    (hR : ∀ v ∈ BondiConv2.fixedUSlice D u, r (u,v) = r' (u,v))
    (hF : ∀ v ∈ BondiConv2.fixedUSlice D u, f (u,v) = g (u,v))
    (hContinuous : ContinuousOn (fun v => r' (u,v)) (BondiConv2.fixedUSlice E u))
    (hStrict : StrictMonoOn (fun v => r' (u,v)) (BondiConv2.fixedUSlice E u))
    (hUnique : UniqueDiffOn ℝ ((fun v => r' (u,v)) '' BondiConv2.fixedUSlice E u))
    (hSmooth : ContDiffOn ℝ k
      (fun x => g (u, Function.invFunOn (fun v => r' (u,v)) (BondiConv2.fixedUSlice E u) x))
      ((fun v => r' (u,v)) '' BondiConv2.fixedUSlice E u)) :
    ∀ v ∈ BondiConv2.fixedUSlice D u,
      exteriorBondiRadialAt D r f k u (r (u,v)) =
        exteriorBondiRadialAt E r' g k u (r' (u,v)) := by
  let I := BondiConv2.fixedUSlice D u
  let J := BondiConv2.fixedUSlice E u
  let R : ℝ → ℝ := fun v => r (u,v)
  let R' : ℝ → ℝ := fun v => r' (u,v)
  let P : ℝ → ℝ := fun x => f (u, Function.invFunOn R I x)
  let Q : ℝ → ℝ := fun x => g (u, Function.invFunOn R' J x)
  have hImage : R '' I = R' '' I := Set.image_congr hR
  have hImageSub : R '' I ⊆ R' '' J := hImage ▸ Set.image_mono hSub
  have hRestricted : StrictMonoOn R' (Icc l w) :=
    hStrict.mono (hInterval ▸ hSub)
  have hRadii : R' l < R' w :=
    hRestricted (left_mem_Icc.mpr hlw.le) (right_mem_Icc.mpr hlw.le) hlw
  have hClosed : R' '' I = Icc (R' l) (R' w) := by
    rw [show I = Icc l w from hInterval]
    exact (hContinuous.mono (hInterval ▸ hSub)).image_Icc_of_monotoneOn hlw.le
      hRestricted.monotoneOn
  have hUniqueSmall : UniqueDiffOn ℝ (R '' I) := by
    rw [hImage,hClosed]
    exact uniqueDiffOn_Icc hRadii
  have hInj : InjOn R I := by
    intro x hx y hy he
    exact hStrict.injOn (hSub hx) (hSub hy) (by simpa only [← hR _ hx,← hR _ hy] using he)
  have hPulled : EqOn P Q (R '' I) := by
    rintro _ ⟨v,hv,rfl⟩
    unfold P Q
    have hRv : R v = R' v := hR v hv
    rw [hInj.leftInvOn_invFunOn hv, hRv, hStrict.injOn.leftInvOn_invFunOn (hSub hv)]
    exact hF v hv
  intro v hv
  change iteratedDerivWithin k P (R '' I) (R v) =
    iteratedDerivWithin k Q (R' '' J) (R' v)
  have hMem : R v ∈ R '' I := mem_image_of_mem R hv
  calc
    _ = iteratedDerivWithin k Q (R '' I) (R v) :=
      iteratedDerivWithin_congr hPulled hMem
    _ = _ := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hImageSub hUniqueSmall hUnique hSmooth hMem,
        show R v = R' v from hR v hv]

end CriticalCollapse.P66ExtA
