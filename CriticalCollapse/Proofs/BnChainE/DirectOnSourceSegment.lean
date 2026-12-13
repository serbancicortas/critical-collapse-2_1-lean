module

public import CriticalCollapse.Proofs.BnChainE.DirectExactSegment
public import CriticalCollapse.Proofs.BnChainD.JetReconstruction

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology DoubleNull BnChainD Bnc181

/-- Graph node BNC-07/route-direct.
On the common chart, apply the complete BNC-06 conclusion on the
prescribed compact segment and obtain the inverse and datum limits on
their respective closed radius intervals. -/
theorem bnc07_routeDirect_on_source_segment_of_inputs
    {Λ a u X R μ C : ℝ} {un Xn : ℕ → ℝ}
    {Ω r φ Ωstar rstar φstar : ℝ × ℝ → ℝ}
    {Ωn rn φn : ℕ → ℝ × ℝ → ℝ}
    (hau : a < u) (huX : u < X) (haun : ∀ n, a < un n) (hunXn : ∀ n, un n < Xn n)
    (hX : Tendsto Xn atTop (𝓝 X))
    (hR : 0 < R) (hμ : 0 < μ) (hC : 0 < C) :
    let K := bnc04Domain a u X
    let Kn := fun n => bnc04Domain a (un n) (Xn n)
    ∀ (_hsol : IsDoubleNullSolution 3 Λ K Ω r φ)
      (_hsoln : ∀ n, IsDoubleNullSolution 3 Λ (Kn n) (Ωn n) (rn n) (φn n))
      (_hzero : r (a,a)=0) (_hzeron : ∀ n, rn n (a,a)=0)
      (_hpos : ∀ w ∈ Icc a X, 0 < partialV K r (a,w))
      (_hposn : ∀ n, ∀ w ∈ Icc a (Xn n), 0 < partialV (Kn n) (rn n) (a,w))
      (_hbound : ∀ w ∈ Icc a X, |partialV K r (a,w)| ≤ C)
      (_hmargin : R+μ ≤ r (a,X))
      (_hBnc06 :
        (EqOn Ωstar Ω K ∧ EqOn rstar r K ∧ EqOn φstar φ K) ∧
        (∀ α : ℕ → ℕ, StrictMono α → ∃ β : ℕ → ℕ, StrictMono β ∧
          ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
            TendstoUniformlyOn (fun n => bnc05Jet (Kn (α (β n))) (Ωn (α (β n))))
              (bnc05Jet K Ω) atTop Q ∧
            TendstoUniformlyOn (fun n => bnc05Jet (Kn (α (β n))) (rn (α (β n))))
              (bnc05Jet K r) atTop Q ∧
            TendstoUniformlyOn (fun n => bnc05Jet (Kn (α (β n))) (φn (α (β n))))
              (bnc05Jet K φ) atTop Q) ∧
        ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
          TendstoUniformlyOn (fun n => bnc05Jet (Kn n) (Ωn n)) (bnc05Jet K Ω) atTop Q ∧
          TendstoUniformlyOn (fun n => bnc05Jet (Kn n) (rn n)) (bnc05Jet K r) atTop Q ∧
          TendstoUniformlyOn (fun n => bnc05Jet (Kn n) (φn n)) (bnc05Jet K φ) atTop Q),
    let b := X-μ/(4*C)
    let S : Set (ℝ × ℝ) := {a} ×ˢ Icc a b
    let ξ := Function.invFunOn (fun w => r (a,w)) (Icc a X)
    let ξn := fun n => Function.invFunOn (fun w => rn n (a,w)) (Icc a (Xn n))
    IsCompact S ∧ S ⊆ bnc05OpenPolygon a u X ∧
      MapsTo ξ (Icc 0 (R+μ/2)) (Icc a b) ∧
      (∀ᶠ n in atTop, MapsTo (ξn n) (Icc 0 (R+μ/2)) (Icc a b)) ∧
      (∀ j ≤ 2,
        TendstoUniformlyOn
          (fun n => iteratedDerivWithin j (fun w => rn n (a,w)) (Icc a b))
          (iteratedDerivWithin j (fun w => r (a,w)) (Icc a b)) atTop (Icc a b) ∧
        TendstoUniformlyOn
          (fun n => iteratedDerivWithin j (fun w => φn n (a,w)) (Icc a b))
          (iteratedDerivWithin j (fun w => φ (a,w)) (Icc a b)) atTop (Icc a b)) ∧
      Tendsto (fun n => YClass.ckNorm 2 (R+μ/2) (ξn n-ξ)) atTop (𝓝 0) ∧
      Tendsto (fun n => YClass.ckNorm 2 R
        ((fun w => φn n (a,w)) ∘ ξn n - (fun w => φ (a,w)) ∘ ξ)) atTop (𝓝 0) := by
  intro K Kn hsol hsoln hzero hzeron hpos hposn hbound hmargin hBnc06 b S ξ ξn
  have hmap {U Y : ℝ} (haU : a < U) :
      MapsTo (fun w : ℝ => (a,w)) (Icc a Y) (bnc04Domain a U Y) :=
    fun _ hw => ⟨le_rfl,haU.le,hw.1,hw.2⟩
  have hline {U Y : ℝ} (haU : a < U) {k : ℕ} {g : ℝ × ℝ → ℝ}
      (hg : ContDiffOn ℝ k g (bnc04Domain a U Y)) :
      ContDiffOn ℝ k (fun w => g (a,w)) (Icc a Y) :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) (hmap haU)
  have hder {U Y : ℝ} (haU : a < U) (haY : a < Y) {g : ℝ × ℝ → ℝ}
      (hg : ContDiffOn ℝ 1 g (bnc04Domain a U Y))
      (w : ℝ) (hw : w ∈ Icc a Y) :
      derivWithin (fun s => g (a,s)) (Icc a Y) w = partialV (bnc04Domain a U Y) g (a,w) := by
    have hp := ((hg.differentiableOn (by norm_num)) _ (hmap haU hw)).hasFDerivWithinAt
    have ht : HasDerivWithinAt (fun s : ℝ => (a,s)) (0,1) (Icc a Y) w :=
      (hasDerivWithinAt_const w _ a).prodMk (hasDerivWithinAt_id w _)
    exact (hp.comp_hasDerivWithinAt w ht (hmap haU)).derivWithin (uniqueDiffOn_Icc haY w hw)
  have hr : ContDiffOn ℝ 3 (fun w => r (a,w)) (Icc a X) :=
    hline hau (hsol.2.2.2.1.of_le (by norm_num))
  have hrn (n : ℕ) : ContDiffOn ℝ 3 (fun w => rn n (a,w)) (Icc a (Xn n)) :=
    hline (haun n) ((hsoln n).2.2.2.1.of_le (by norm_num))
  have hpr : ∀ w ∈ Icc a X, 0 < derivWithin (fun s => r (a,s)) (Icc a X) w := by
    intro w hw
    rw [hder hau (hau.trans huX) (hsol.2.2.2.1.of_le (by norm_num)) w hw]
    exact hpos w hw
  have hprn : ∀ n w, w ∈ Icc a (Xn n) →
      0 < derivWithin (fun s => rn n (a,s)) (Icc a (Xn n)) w := by
    intro n w hw
    rw [hder (haun n) ((haun n).trans (hunXn n)) ((hsoln n).2.2.2.1.of_le (by norm_num)) w hw]
    exact hposn n w hw
  have hbnd : ∀ w ∈ Icc a X, |derivWithin (fun s => r (a,s)) (Icc a X) w| ≤ C := by
    intro w hw
    rw [hder hau (hau.trans huX) (hsol.2.2.2.1.of_le (by norm_num)) w hw]
    exact hbound w hw
  have htrace (c : ℝ) (hac : a < c) (hcX : c < X)
      {g : ℝ × ℝ → ℝ} {gn : ℕ → ℝ × ℝ → ℝ}
      (hg : ContDiffOn ℝ 2 g K) (hgn : ∀ n, ContDiffOn ℝ 2 (gn n) (Kn n))
      (hl : TendstoUniformlyOn (fun n => bnc05Jet (Kn n) (gn n))
        (bnc05Jet K g) atTop ({a} ×ˢ Icc a c)) :
      ∀ j ≤ 2, TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fun w => gn n (a,w)) (Icc a c))
        (iteratedDerivWithin j (fun w => g (a,w)) (Icc a c)) atTop (Icc a c) := by
    have hm : ∀ᶠ n in atTop, ∀ w ∈ Icc a c, (a,w) ∈ Kn n := by
      filter_upwards [hX.eventually (eventually_gt_nhds hcX)] with n hn w hw
      exact hmap (haun n) ⟨hw.1,hw.2.trans hn.le⟩
    apply bnc07_slice_jet_limit hac (fun n => (hsoln n).2.1) hsol.2.1 hgn hg hm
      (fun w hw => hmap hau ⟨hw.1,hw.2.trans hcX.le⟩)
    intro j hj
    interval_cases j
    · exact bnc05_jet_coordinate_limit hl 0
    · exact bnc05_jet_coordinate_limit hl 2
    · exact bnc05_jet_coordinate_limit hl 6
  have hjets (c : ℝ) (hac : a < c) (hcX : c < X) : ∀ j ≤ 2,
      TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fun w => rn n (a,w)) (Icc a c))
        (iteratedDerivWithin j (fun w => r (a,w)) (Icc a c)) atTop (Icc a c) ∧
      TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fun w => φn n (a,w)) (Icc a c))
        (iteratedDerivWithin j (fun w => φ (a,w)) (Icc a c)) atTop (Icc a c) := by
    have hQ : ({a} ×ˢ Icc a c : Set (ℝ × ℝ)) ⊆ bnc05OpenPolygon a u X := by
      rintro ⟨p,w⟩ ⟨hp,hw⟩
      have he : p = a := mem_singleton_iff.mp hp
      subst p
      exact ⟨le_rfl,hau,hw.1,hw.2.trans_lt hcX⟩
    obtain ⟨_,hRad,hPhi⟩ := hBnc06.2.2 _ (isCompact_singleton.prod isCompact_Icc) hQ
    exact fun j hj => ⟨htrace c hac hcX (hsol.2.2.2.1.of_le (by norm_num))
        (fun n => (hsoln n).2.2.2.1.of_le (by norm_num)) hRad j hj,
      htrace c hac hcX (hsol.2.2.2.2.1.of_le (by norm_num))
        (fun n => (hsoln n).2.2.2.2.1.of_le (by norm_num)) hPhi j hj⟩
  obtain ⟨hCompact,hSub,hRef,hSeq,hLimits⟩ :=
    bnc07_source_segment_of_compact_jets hau huX hR hμ hC hX hr hrn hpr hprn
      hzero hzeron hbnd hmargin hjets
  obtain ⟨hab,hbX,hcover⟩ :=
    bnc07_source_segment_bounds (hau.trans huX) hR hμ hC hr hzero hbnd hmargin
  have hsub : Icc a b ⊆ Icc a X := Icc_subset_Icc le_rfl hbX.le
  have hφ : ContDiffOn ℝ 2 (fun w => φ (a,w)) (Icc a X) :=
    hline hau (hsol.2.2.2.2.1.of_le (by norm_num))
  have hφn (n : ℕ) : ContDiffOn ℝ 2 (fun w => φn n (a,w)) (Icc a (Xn n)) :=
    hline (haun n) ((hsoln n).2.2.2.2.1.of_le (by norm_num))
  have hpos' : ∀ x ∈ Icc a b, 0 < derivWithin (fun w => r (a,w)) (Icc a b) x := by
    intro x hx
    rw [derivWithin_subset hsub (uniqueDiffOn_Icc hab x hx)
      (hr.differentiableOn (by norm_num) _ (hsub hx))]
    exact hpr x (hsub hx)
  have hbEvent : ∀ᶠ n in atTop, b < Xn n := hX.eventually (eventually_gt_nhds hbX)
  have hlim := ((hLimits 0 (by omega)).1).tendsto_at
    (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
  simp only [iteratedDerivWithin_zero] at hlim
  have hcoverN : ∀ᶠ n in atTop, R+μ/2 < rn n (a,b) :=
    hlim.eventually (eventually_gt_nhds hcover)
  have hRadial (j : ℕ) (hj : j ≤ 2) := (hLimits j hj).1
  have hIdentity (j : ℕ) (_hj : j ≤ 2) :
      TendstoUniformlyOn (fun _ : ℕ => iteratedDerivWithin j id (Icc a b))
        (iteratedDerivWithin j id (Icc a b)) atTop (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr (fun ε hε =>
      Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε))
  have hregId : ∀ᶠ n in atTop,
      ContDiffOn ℝ 3 (fun w => rn n (a,w)) (Icc a b) ∧
      ContDiffOn ℝ 2 id (Icc a b) ∧ rn n (a,a)=0 := by
    filter_upwards [hbEvent] with n hn
    exact ⟨(hrn n).mono (Icc_subset_Icc le_rfl hn.le),contDiffOn_id,hzeron n⟩
  have hInverse := (bnc07_routeDirect_eventually hab
    (show 0 < R+μ/2 by positivity) (hr.mono hsub) contDiffOn_id hregId
    hzero hcover hpos' hRadial hIdentity).2
  have hreg : ∀ᶠ n in atTop,
      ContDiffOn ℝ 3 (fun w => rn n (a,w)) (Icc a b) ∧
      ContDiffOn ℝ 2 (fun w => φn n (a,w)) (Icc a b) ∧ rn n (a,a)=0 := by
    filter_upwards [hbEvent] with n hn
    have hsubN : Icc a b ⊆ Icc a (Xn n) := Icc_subset_Icc le_rfl hn.le
    exact ⟨(hrn n).mono hsubN,(hφn n).mono hsubN,hzeron n⟩
  have hData := (bnc07_routeDirect_eventually hab hR (hr.mono hsub) (hφ.mono hsub)
    hreg hzero (show R < r (a,b) by linarith) hpos' hRadial
    (fun j hj => (hLimits j hj).2)).2
  have hRefEq := bnc07_inverse_restrict hab hbX.le hr hpr hzero hcover.le
  refine ⟨hCompact,hSub,hRef,hSeq,hLimits,?_,?_⟩
  · simp only [Function.id_comp] at hInverse
    apply hInverse.congr'
    filter_upwards [hbEvent,hcoverN] with n hn hncover
    have hSeqEq := bnc07_inverse_restrict hab hn.le (hrn n) (hprn n) (hzeron n) hncover.le
    apply bnc07_ckNorm_congr
    intro ρ hρ
    exact congrArg₂ (· - ·) (hSeqEq hρ).symm (hRefEq hρ).symm
  · apply hData.congr'
    filter_upwards [hbEvent,hcoverN] with n hn hncover
    have hSeqEq := bnc07_inverse_restrict hab hn.le (hrn n) (hprn n) (hzeron n) hncover.le
    apply bnc07_ckNorm_congr
    intro ρ hρ
    have hρ' : ρ ∈ Icc 0 (R+μ/2) := ⟨hρ.1,by linarith [hρ.2]⟩
    simp only [Pi.sub_apply,Function.comp_apply,ξn,ξ]
    rw [hSeqEq hρ',hRefEq hρ']

end CriticalCollapse.BnChainE
