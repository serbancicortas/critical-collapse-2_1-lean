module

public import CriticalCollapse.Proofs.Mg155.Gauge2
public import CriticalCollapse.Proofs.Mg155.Lip

@[expose] public section

namespace CriticalCollapse.Mg155

open Set Filter Topology

/-- Graph node MG-BONDI-GAUGE (WCC2 l.903-925), for a
`C^k` development (`k ≥ 2`), `0 < a` and `Δ_p = Δ(0,a) \ {(a,a)} ⊆ D` with `∂_v r > 0` on
`Δ_p` (the standing `Λ < 0` is used for `∂_v r ≤ 1/2`, GT-08(c)). Conclusions:
`u_B' = 2 ∂_v r(u,u) ∈ (0,1]` on `[0,a)`, and `Φ(u,v) = (u_B(u), r(u,v))` is a `C^{k+1}`
diffeomorphism of `Δ_p` onto its image (one-sided: all derivatives are within `Δ_p`, and
the inverse is the set-theoretic `invFunOn`). The Bondi unknowns `γ, γ̄, X, w, Y` are
definitions in the source and are not part of the proved conclusion here. -/
theorem mgBondiGauge {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {a : ℝ} (ha : 0 < a) (hDp : deltaP a ⊆ D)
    (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    (∀ u ∈ Ico 0 a, HasDerivWithinAt (uB D r) (2 * partialV D r (u, u)) (Ico 0 a) u ∧
      0 < 2 * partialV D r (u, u) ∧ 2 * partialV D r (u, u) ≤ 1) ∧
    let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (uB D r q.1, r q)
    BijOn Φ (deltaP a) (Φ '' deltaP a) ∧ ContDiffOn ℝ (k + 1 : ℕ) Φ (deltaP a) ∧
      ContDiffOn ℝ (k + 1 : ℕ) (Function.invFunOn Φ (deltaP a)) (Φ '' deltaP a) := by
  classical
  have hsol := h.2.2.2.2.2.1
  have hcont := uB_integrand_continuousOn h hDp
  have huB : ∀ u ∈ Ico 0 a, HasDerivWithinAt (uB D r) (2 * partialV D r (u, u)) (Ico 0 a) u :=
    fun u hu => uB_hasDerivWithinAt hcont hu
  have hpos : ∀ u ∈ Ico 0 a, 0 < 2 * partialV D r (u, u) := fun u hu => by
    linarith [hv (u, u) (diag_mem_deltaP hu)]
  have hle : ∀ u ∈ Ico 0 a, 2 * partialV D r (u, u) ≤ 1 := fun u hu => by
    linarith [BpMon4.gt08_dvRadiusHalf h hΛ (hDp (diag_mem_deltaP hu))]
  refine ⟨fun u hu => ⟨huB u hu, hpos u hu, hle u hu⟩, ?_⟩
  intro Φ
  set S := deltaP a with hS
  have hmono : StrictMonoOn (uB D r) (Ico 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 a)
    · exact fun x hx => (huB x hx).continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hd := (huB x ⟨hx.1.le, hx.2⟩).hasDerivAt (Ico_mem_nhds hx.1 hx.2)
      rw [hd.deriv]
      exact hpos x ⟨hx.1.le, hx.2⟩
  have hder := uB_integrand_contDiffOn h hDp
  have huBsm : ContDiffOn ℝ (k + 1 : ℕ) (uB D r) (Ico 0 a) := by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 a)]
    refine ⟨fun x hx => (huB x hx).differentiableWithinAt, by simp, ?_⟩
    exact hder.congr (fun x hx => (huB x hx).derivWithin ((uniqueDiffOn_Ico 0 a) x hx))
  have hr : ContDiffOn ℝ (k + 1 : ℕ) r D := hsol.2.2.2.1
  have hdr : DifferentiableOn ℝ r D :=
    hr.differentiableOn (by exact_mod_cast (show k + 1 ≠ 0 by omega))
  have hSpos : S ⊆ Gt36P.Chart.positiveBondiRegion D r := fun q hq => ⟨hDp hq, hv q hq⟩
  have hchart := Gt36P.Chart.gt36_subregion_chart h hSpos
  have hBinj : InjOn (Gt36.bondiMap r) S := hchart.1.injOn
  have hΦ : ContDiffOn ℝ (k + 1 : ℕ) Φ S :=
    (huBsm.comp contDiffOn_fst (fun q hq => fst_mem_Ico hq)).prodMk (hr.mono hDp)
  have hinj : InjOn Φ S := by
    intro q hq q' hq' heq
    have h1 : uB D r q.1 = uB D r q'.1 := congrArg Prod.fst heq
    have h2 : r q = r q' := congrArg Prod.snd heq
    have h3 : q.1 = q'.1 := hmono.injOn (fst_mem_Ico hq) (fst_mem_Ico hq') h1
    exact hBinj hq hq' (Prod.ext h3 h2)
  have hsurj : SurjOn Φ S (Φ '' S) := surjOn_image Φ S
  have hmap := hsurj.mapsTo_invFunOn
  have hright := hsurj.rightInvOn_invFunOn
  refine ⟨⟨fun q hq => mem_image_of_mem Φ hq, hinj, hsurj⟩, hΦ, ?_⟩
  -- differential
  have hc : ∀ q ∈ S, 2 * partialV D r (q.1, q.1) ≠ 0 := fun q hq => (hpos q.1 (fst_mem_Ico hq)).ne'
  have hb : ∀ q ∈ S, partialV D r q ≠ 0 := fun q hq => (hv q hq).ne'
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun q =>
    if hq : q ∈ S then
      gaugeDiffEquiv (2 * partialV D r (q.1, q.1)) (partialU D r q) (partialV D r q)
        (hc q hq) (hb q hq)
    else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have he : ∀ q ∈ S, HasFDerivWithinAt Φ (e q : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) S q := by
    intro q hq
    have hu1 : HasFDerivWithinAt (fun q : ℝ × ℝ => uB D r q.1)
        ((2 * partialV D r (q.1, q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) S q :=
      (huB q.1 (fst_mem_Ico hq)).comp_hasFDerivWithinAt q
        (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := q) (s := S)) (fun x hx => fst_mem_Ico hx)
    have hr1 : HasFDerivWithinAt r (fderivWithin ℝ r D q) S q :=
      ((hdr q (hDp hq)).hasFDerivWithinAt).mono hDp
    have hd := hu1.prodMk hr1
    rw [Calc.fderivWithin_eq_partials] at hd
    have heq : (e q : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
        ((2 * partialV D r (q.1, q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (partialU D r q • ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialV D r q • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      simp only [e, hq, dite_true]
      ext <;> simp [gaugeDiffEquiv]
    rw [heq]
    exact hd
  -- continuity of the inverse
  have hg : ContinuousOn (Function.invFunOn Φ S) (Φ '' S) := by
    rintro _ ⟨q0, hq0, rfl⟩
    obtain ⟨b, hb1, hb2⟩ := exists_between (fst_mem_Ico hq0).2
    have hq01 := (fst_mem_Ico hq0).1
    have hbI : b ∈ Ico 0 a := ⟨by linarith, hb2⟩
    have hKS : remainderRegion b a ⊆ S := by
      intro q hq
      rw [hS, mem_deltaP_iff]
      exact ⟨hq.1, hq.2.2.1, hq.2.2.2, by linarith [hq.2.1]⟩
    have hq0K : q0 ∈ remainderRegion b a := by
      have := mem_deltaP_iff.1 hq0
      exact ⟨this.1, hb1.le, this.2.1, this.2.2.1⟩
    have hcK := Gt36P.Chart.gt36_continuousOn_invFunOn (remainderRegion_isCompact b a)
      (hΦ.continuousOn.mono hKS) (hinj.mono hKS)
    have h1 := hcK _ ⟨q0, hq0K, rfl⟩
    have h2 : ContinuousWithinAt (Function.invFunOn Φ S) (Φ '' remainderRegion b a) (Φ q0) := by
      refine h1.congr (fun w hw => ?_) ?_
      · obtain ⟨q, hq, rfl⟩ := hw
        rw [(hinj.mono hKS).leftInvOn_invFunOn hq, hinj.leftInvOn_invFunOn (hKS hq)]
      · rw [(hinj.mono hKS).leftInvOn_invFunOn hq0K, hinj.leftInvOn_invFunOn hq0]
    have hnhds : Φ '' remainderRegion b a ∈ 𝓝[Φ '' S] (Φ q0) := by
      refine mem_nhdsWithin.2 ⟨{w | w.1 < uB D r b}, isOpen_lt continuous_fst continuous_const,
        hmono (fst_mem_Ico hq0) hbI hb1, ?_⟩
      rintro w ⟨hw1, q, hq, rfl⟩
      refine ⟨q, ?_, rfl⟩
      have hqI := fst_mem_Ico hq
      have hlt : q.1 < b := by
        by_contra hh
        have := hmono.monotoneOn hbI hqI (not_lt.mp hh)
        exact absurd hw1 (not_lt.mpr this)
      have hm := mem_deltaP_iff.1 hq
      exact ⟨hm.1, hlt.le, hm.2.1, hm.2.2.1⟩
    exact h2.mono_of_mem_nhdsWithin hnhds
  exact Gt36P.Chart.gt36_inverse_contDiffOn (deltaP_uniqueDiffOn ha) hΦ e he hg hmap hright

end CriticalCollapse.Mg155
