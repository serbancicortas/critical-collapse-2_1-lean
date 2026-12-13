module

public import CriticalCollapse.Proofs.NonColl.FullWidth
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter CentreExt Geom B0 NCData
open scoped Topology

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). The first strip has unique derivatives at its closed corner. -/
private theorem firstStrip_uniqueDiffOn {a t : ℝ} {g g' : ℝ → ℝ}
    (hat : a < t) (hd : ∀ u ∈ Icc a t, HasDerivAt g (g' u) u)
    (hp : ∀ u ∈ Icc a t, 0 < g' u) :
    UniqueDiffOn ℝ {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ p.2 ∈ Icc (g p.1) (g t)} := by
  let T := centreTriangle a t
  let F := fun p : ℝ × ℝ => (p.1,g p.2)
  have hcont : ContinuousOn g (Icc a t) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Icc a t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a t) hcont
    intro u hu
    rw [(hd u (interior_subset hu)).deriv]
    exact hp u (interior_subset hu)
  have himage : F '' T = {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ p.2 ∈ Icc (g p.1) (g t)} := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hu : q.1 ∈ Icc a t := ⟨hq.1,hq.2.1.trans hq.2.2⟩
      have hv : q.2 ∈ Icc a t := ⟨hq.1.trans hq.2.1,hq.2.2⟩
      exact ⟨hu,hmono.monotoneOn hu hv hq.2.1,
        hmono.monotoneOn hv ⟨hat.le,le_rfl⟩ hq.2.2⟩
    · intro hp
      have hs : Icc p.1 t ⊆ Icc a t := Icc_subset_Icc hp.1.1 le_rfl
      have hI : g '' Icc p.1 t = Icc (g p.1) (g t) :=
        (hcont.mono hs).image_Icc_of_monotoneOn hp.1.2 (hmono.monotoneOn.mono hs)
      obtain ⟨v,hv,he⟩ := hI ▸ hp.2
      exact ⟨(p.1,v),⟨hp.1.1,hv.1,hv.2⟩,Prod.ext rfl he⟩
  rw [← himage]
  apply (uniqueDiffOn_centreTriangle hat).image
    (f' := fun p => (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (g' p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))
  · intro p hp
    have hv : p.2 ∈ Icc a t := ⟨hp.1.trans hp.2.1,hp.2.2⟩
    exact (hasFDerivAt_fst.prodMk ((hd p.2 hv).comp_hasFDerivAt p hasFDerivAt_snd)).hasFDerivWithinAt
  · intro p hpT
    have hne := (hp p.2 ⟨hpT.1.trans hpT.2.1,hpT.2.2⟩).ne'
    apply Function.Surjective.denseRange
    intro q
    refine ⟨(q.1,q.2 / g' p.2),Prod.ext rfl ?_⟩
    change g' p.2 * (q.2 / g' p.2) = q.2
    field_simp

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). In the common chart the within-domain mixed jets
of the first strip, second strip and full exterior agree on both cut
lines. The first strip is the differentiable image of the centre
triangle. This treats the point where its curved boundary meets the cut. -/
theorem mainNoncollapsingProposition_fullWidthInterfaceJets
    {a t κ X : ℝ} {g g' : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {k : ℕ}
    (hat : a < t) (hcut : t < g t) (hκ : g t < κ) (hX : κ < X)
    (hcurve : ∀ u ∈ Icc a t, u ≤ g u)
    (hd : ∀ u ∈ Icc a t, HasDerivAt g (g' u) u)
    (hp : ∀ u ∈ Icc a t, 0 < g' u)
    (hD : UniqueDiffOn ℝ (kM a t X)) (hf : ContDiffOn ℝ k f (kM a t X)) :
    let L := {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ p.2 ∈ Icc (g p.1) (g t)}
    let M := Icc a t ×ˢ Icc (g t) κ
    let R := Icc a t ×ˢ Icc κ X
    ∀ i j, i+j ≤ k → ∀ u ∈ Icc a t,
      ((partialU L)^[i] ((partialV L)^[j] f)) (u,g t) =
        ((partialU M)^[i] ((partialV M)^[j] f)) (u,g t) ∧
      ((partialU M)^[i] ((partialV M)^[j] f)) (u,κ) =
        ((partialU R)^[i] ((partialV R)^[j] f)) (u,κ) := by
  intro L M R i j hij u hu
  have hmono : MonotoneOn g (Icc a t) := by
    apply (strictMonoOn_of_deriv_pos (convex_Icc a t)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_).monotoneOn
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hp x (interior_subset hx)
  have hL : L ⊆ kM a t X := fun p h =>
    ⟨h.1.1,h.1.2,(hcurve p.1 h.1).trans h.2.1,h.2.2.trans (hκ.trans hX).le⟩
  have hM : M ⊆ kM a t X := fun p h =>
    ⟨h.1.1,h.1.2,h.1.2.trans (hcut.le.trans h.2.1),h.2.2.trans hX.le⟩
  have hR : R ⊆ kM a t X := fun p h =>
    ⟨h.1.1,h.1.2,h.1.2.trans ((hcut.trans hκ).le.trans h.2.1),h.2.2⟩
  have hj : ContDiffOn ℝ (i+j : ℕ) f (kM a t X) := hf.of_le (by exact_mod_cast hij)
  have hLJ := mainNoncollapsing_mixedJetRestrict hL (firstStrip_uniqueDiffOn hat hd hp) hD i j hj
  have hMJ := mainNoncollapsing_mixedJetRestrict hM ((uniqueDiffOn_Icc hat).prod
    (uniqueDiffOn_Icc hκ)) hD i j hj
  have hRJ := mainNoncollapsing_mixedJetRestrict hR ((uniqueDiffOn_Icc hat).prod
    (uniqueDiffOn_Icc hX)) hD i j hj
  have hlu : (u,g t) ∈ L := ⟨hu,hmono hu ⟨hat.le,le_rfl⟩ hu.2,le_rfl⟩
  have hmu : (u,g t) ∈ M := ⟨hu,le_rfl,hκ.le⟩
  have hmv : (u,κ) ∈ M := ⟨hu,hκ.le,le_rfl⟩
  have hrv : (u,κ) ∈ R := ⟨hu,le_rfl,hX.le⟩
  exact ⟨(hLJ hlu).trans (hMJ hmu).symm,(hMJ hmv).trans (hRJ hrv).symm⟩

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(arXiv v1 L.2444–2453). The negative power charts have positive derivative. -/
private theorem negativePowerCurve_deriv {A q u : ℝ} (hA : 0 < A) (hq : 0 < q) (hu : u < 0) :
    HasDerivAt (fun v : ℝ => -A * |v| ^ q) (A * (q * (-u) ^ (q-1))) u ∧
      0 < A * (q * (-u) ^ (q-1)) := by
  refine ⟨?_,mul_pos hA (mul_pos hq (Real.rpow_pos_of_pos (neg_pos.mpr hu) _))⟩
  have h := (((hasDerivAt_id u).neg.rpow_const (p := q)
    (Or.inl (neg_ne_zero.mpr hu.ne))).const_mul (-A))
  have h' : HasDerivAt (fun v : ℝ => -A * (-v) ^ q) (A * (q * (-u) ^ (q-1))) u := by
    convert h using 1 <;> simp
  apply h'.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hu] with v hv
  rw [abs_of_neg hv]

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). A monotone chart maps the entire closed vertical interval. -/
private theorem verticalStripe_image {a t : ℝ} {lo hi F : ℝ → ℝ}
    (hc : ContinuousOn F (Iic 0)) (hm : MonotoneOn F (Iic 0))
    (horder : ∀ u ∈ Icc a t, lo u ≤ hi u ∧ hi u ≤ 0) :
    (fun p : ℝ × ℝ => (p.1,F p.2)) ''
      {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} =
      {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ p.2 ∈ Icc (F (lo p.1)) (F (hi p.1))} := by
  have hi' (u : ℝ) (hu : u ∈ Icc a t) :
      F '' Icc (lo u) (hi u) = Icc (F (lo u)) (F (hi u)) := by
    have hs : Icc (lo u) (hi u) ⊆ Iic 0 := fun _ hv => hv.2.trans (horder u hu).2
    exact (hc.mono hs).image_Icc_of_monotoneOn (horder u hu).1 (hm.mono hs)
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨hq.1,hi' q.1 hq.1 ▸ mem_image_of_mem F hq.2⟩
  · intro hp
    obtain ⟨v,hv,he⟩ := (hi' p.1 hp.1).symm ▸ hp.2
    exact ⟨(p.1,v),⟨hp.1,hv⟩,Prod.ext rfl he⟩

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). Specialize mixed-jet compatibility to the images of
both physical strips and the entire old-V exterior in the whole-cone
chart. The two within-domain jets also agree at the closed endpoints of
both interfaces. Apply with k=3 for scalar and squared lapse and k=4
for area radius. -/
theorem mainNoncollapsingProposition_wholeConeInterfaceJets
    {n : ℕ} (hn : 1 ≤ n) {a t V₀ c Λ ε d : ℝ} {K J : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} {k : ℕ}
    (hat : a < t) (ht : t < 0) (hV : 0 < V₀) (hΛ : Λ < 0) (hc : cEps c ε ≠ 0)
    (hSmall : |a| < (curveCoeffEps c Λ ε) ^ (-(1 / ((cEps c ε)^2 + 1))))
    (hd : b0Vchart n t < d)
    (hK : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    (hKe : EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0Vchart n t) d))
    (hf : ContDiffOn ℝ k f (kM a t (K V₀))) :
    let F := fun v : ℝ => if v ≤ t then v else K (b0Vchart n v)
    let cut := vCurveEps c Λ ε t
    let L := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
      (regionIIEps a t c Λ ε ∩ {p | p.2 ≤ cut})
    let M := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
      (regionIIEps a t c Λ ε ∩ {p | cut ≤ p.2})
    let R := (fun p : ℝ × ℝ => (p.1,K p.2)) '' regionExtEps a t V₀
    ∀ i j, i+j ≤ k → ∀ u ∈ Icc a t,
      ((partialU L)^[i] ((partialV L)^[j] f)) (u,F cut) =
        ((partialU M)^[i] ((partialV M)^[j] f)) (u,F cut) ∧
      ((partialU M)^[i] ((partialV M)^[j] f)) (u,K 0) =
        ((partialU R)^[i] ((partialV R)^[j] f)) (u,K 0) := by
  intro F cut L M R
  let cv := vCurveEps c Λ ε
  let g := F ∘ cv
  have hKn : StrictMono K := strictMono_of_deriv_pos fun x => by rw [(hK x).1.deriv]; exact (hK x).2
  have hKcont : Continuous K := continuous_iff_continuousAt.mpr fun x => (hK x).1.continuousAt
  have hpow := chartExp_pos hn
  have hVC : Continuous (b0Vchart n) := by
    unfold b0Vchart
    exact (continuous_abs.rpow_const fun _ => Or.inr hpow.le).neg
  have hzero : b0Vchart n 0 = 0 := by
    simp only [b0Vchart,abs_zero,Real.zero_rpow hpow.ne',neg_zero]
  have hFzero : F 0 = K 0 := by simp [F,not_le.mpr ht,hzero]
  have hFd (v : ℝ) (hv : v < 0) : ∃ j > 0, HasDerivAt F j v := by
    rcases lt_trichotomy v t with hlt | heq | hgt
    · refine ⟨1,one_pos,(hasDerivAt_id v).congr_of_eventuallyEq ?_⟩
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact ite_eq_left hx.le
    · subst v
      refine ⟨1,one_pos,(hasDerivAt_id t).congr_of_eventuallyEq ?_⟩
      have hNear : ∀ᶠ x in 𝓝 t, b0Vchart n x < d :=
        hVC.continuousAt.eventually_lt_const hd
      filter_upwards [hNear,Iio_mem_nhds ht] with x hxD hx0
      by_cases hx : x ≤ t
      · exact ite_eq_left hx
      · have hxV := (b0Vchart_lt_iff hn ht hx0).2 (lt_of_not_ge hx)
        simp only [F,ite_eq_right hx]
        exact (hKe ⟨hxV.le,hxD.le⟩).trans (BnChainA.bnc01_power_inverse hn hx0)
    · obtain ⟨hD,hDpos⟩ := negativePowerCurve_deriv (A := 1) one_pos hpow hv
      have hVd : HasDerivAt (b0Vchart n) (1 * ((1 / (2 * (n : ℝ))) * (-v) ^
          (1 / (2 * (n : ℝ))-1))) v := by
        change HasDerivAt (fun x : ℝ => -|x| ^ (1 / (2 * (n : ℝ)))) _ v
        simpa only [neg_one_mul] using hD
      refine ⟨_,mul_pos (hK _).2 hDpos,((hK _).1.comp v hVd).congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact ite_eq_right hx.not_ge
  have hFcont : ContinuousOn F (Iic 0) := by
    intro v hv
    rcases hv.lt_or_eq with hv' | rfl
    · obtain ⟨_,_,h⟩ := hFd v hv'
      exact h.continuousAt.continuousWithinAt
    · apply ((hKcont.comp hVC).continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact ite_eq_right hx.not_ge
  have hFmono : StrictMonoOn F (Iic 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic 0) hFcont
    intro v hv
    rw [interior_Iic] at hv
    obtain ⟨j,hj,h⟩ := hFd v hv
    rwa [h.deriv]
  have cvOrder (u : ℝ) (hu : u ∈ Icc a t) : u < cv u ∧ cv u < 0 :=
    ⟨vCurveEps_gt_u_onInterval hΛ hc (hat.trans ht) ht hSmall u hu,
      vCurveEps_neg c Λ ε u hΛ hc (hu.2.trans_lt ht)⟩
  have hcvmono (u : ℝ) (hu : u ∈ Icc a t) : cv u ≤ cut := by
    have hq : 0 ≤ 1 + alphaEps c ε / (cEps c ε)^2 := by unfold alphaEps; positivity
    have hA : 0 ≤ curveCoeffEps c Λ ε :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hAbs : |t| ≤ |u| := by
      rw [abs_of_neg ht,abs_of_neg (hu.2.trans_lt ht)]
      exact neg_le_neg hu.2
    have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) hAbs hq) hA
    simpa only [cv,cut,vCurveEps,curveCoeffEps,neg_mul] using neg_le_neg hp
  have hCut := cvOrder t ⟨hat.le,le_rfl⟩
  have htC : t < g t := by
    have h := hFmono ht.le hCut.2.le hCut.1
    simpa [g,Function.comp_def,F,show ¬ cv t ≤ t from hCut.1.not_ge] using h
  have hκ : g t < K 0 := hFzero ▸ hFmono hCut.2.le le_rfl hCut.2
  have hX := hKn hV
  have hg (u : ℝ) (hu : u ∈ Icc a t) : u ≤ g u := by
    have h := hFmono.monotoneOn (hu.2.trans ht.le) (cvOrder u hu).2.le (cvOrder u hu).1.le
    simpa [g,Function.comp_def, F,hu.2] using h
  have hgDer (u : ℝ) (hu : u ∈ Icc a t) : ∃ q > 0, HasDerivAt g q u := by
    have hA : 0 < curveCoeffEps c Λ ε := by
      unfold curveCoeffEps
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
    have hq : 0 < 1 + alphaEps c ε / (cEps c ε)^2 := by unfold alphaEps; positivity
    obtain ⟨hdu,hdu0⟩ := negativePowerCurve_deriv hA hq (hu.2.trans_lt ht)
    let q := 1 + alphaEps c ε / (cEps c ε)^2
    have hdcv : HasDerivAt cv (curveCoeffEps c Λ ε * (q * (-u) ^ (q-1))) u := by
      convert hdu using 1
      funext x
      simp only [cv,vCurveEps,curveCoeffEps,neg_mul]
    obtain ⟨j,hj,hdf⟩ := hFd (cv u) (cvOrder u hu).2
    exact ⟨_,mul_pos hj hdu0,hdf.comp u hdcv⟩
  have hLe : L = {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ p.2 ∈ Icc (g p.1) (g t)} := by
    have hs : regionIIEps a t c Λ ε ∩ {p | p.2 ≤ cut} =
        {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ p.2 ∈ Icc (cv p.1) cut} := by
      ext p
      exact ⟨fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2.1,h.2⟩,
        fun h => ⟨⟨h.1.1,h.1.2,h.2.1,h.2.2.trans hCut.2.le⟩,h.2.2⟩⟩
    dsimp only [L]
    rw [hs]
    exact verticalStripe_image hFcont hFmono.monotoneOn fun u hu => ⟨hcvmono u hu,hCut.2.le⟩
  have hMe : M = Icc a t ×ˢ Icc (g t) (K 0) := by
    have hs : regionIIEps a t c Λ ε ∩ {p | cut ≤ p.2} = Icc a t ×ˢ Icc cut 0 := by
      ext p
      exact ⟨fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2,h.1.2.2.2⟩,
        fun h => ⟨⟨h.1.1,h.1.2,(hcvmono p.1 h.1).trans h.2.1,h.2.2⟩,h.2.1⟩⟩
    dsimp only [M]
    rw [hs]
    change (fun p : ℝ × ℝ => (p.1,F p.2)) ''
      {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ p.2 ∈ Icc cut 0} = _
    rw [verticalStripe_image hFcont hFmono.monotoneOn (fun _ _ => ⟨hCut.2.le,le_rfl⟩)]
    rw [← hFzero]
    rfl
  have hRe : R = Icc a t ×ˢ Icc (K 0) (K V₀) := by
    have hIm := hKcont.continuousOn.image_Icc_of_monotoneOn hV.le (hKn.monotone.monotoneOn _)
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨hq.1,hq.2.1⟩,hIm ▸ mem_image_of_mem K ⟨hq.2.2.1,hq.2.2.2⟩⟩
    · intro hp
      obtain ⟨v,hv,he⟩ := hIm.symm ▸ hp.2
      exact ⟨(p.1,v),⟨hp.1.1,hp.1.2,hv.1,hv.2⟩,Prod.ext rfl he⟩
  let dg := fun u => deriv g u
  have hDer (u : ℝ) (hu : u ∈ Icc a t) : HasDerivAt g (dg u) u ∧ 0 < dg u := by
    obtain ⟨j,hj,h⟩ := hgDer u hu
    simpa only [dg,h.deriv] using And.intro h hj
  rw [hLe,hMe,hRe]
  exact mainNoncollapsingProposition_fullWidthInterfaceJets hat htC hκ hX hg
    (fun u hu => (hDer u hu).1) (fun u hu => (hDer u hu).2)
    (LocRi191.gtContU_uniqueDiff_kM hat (htC.trans (hκ.trans hX))) hf

end CriticalCollapse.NonColl
