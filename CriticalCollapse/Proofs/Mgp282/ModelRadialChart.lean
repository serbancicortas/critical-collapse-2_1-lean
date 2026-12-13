module

public import CriticalCollapse.Proofs.Mgp282.InitialRadius
public import CriticalCollapse.Proofs.Mgp282.NormalizedFlow

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 BondiS210 MeasureTheory

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): on a closed
flow neighborhood of any positive-time source endpoint, initial-radius
labels give the source C² diffeomorphism. Its Jacobian is positive,
normalized to one at the arbitrary starting time, is the determinant of
the chart, and satisfies the shrinking-free Liouville equation. -/
lemma mgPsiRegStepE_radialChart {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine))
    {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) (hp0 : 0 < p.1)
    {c u₀ : ℝ} (hc : p.1 < c) (hcv : c < p.2) (hu₀ : u₀ ∈ Icc 0 p.1) :
    let U := bondiImage D r (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let ρ := straighteningRadius D P r
    let f := fun v => r (u₀,v)
    let I := Icc c p.2
    let A := Icc (uB D r 0) (uB D r p.1) ×ˢ I
    let W := radiusRelabelMap f '' A
    let Q := flowMap ρ '' A
    let Rn := radiusLabelFlow f I ρ
    let ψn := radiusRelabelMap f ∘ straighteningInverse D P r
    ContDiffOn ℝ 2 Rn W ∧ BijOn (flowMap Rn) W Q ∧
      LeftInvOn ψn (flowMap Rn) W ∧ RightInvOn ψn (flowMap Rn) Q ∧
      ContDiffOn ℝ 2 ψn Q ∧
      (ContDiffOn ℝ 1 (partialV W Rn) W ∧ ∀ q ∈ W, 0 < partialV W Rn q ∧
        (fderivWithin ℝ (flowMap Rn) W q).toLinearMap.det = partialV W Rn q) ∧
      (∀ y ∈ f '' I, Rn (uB D r u₀,y) = y ∧ partialV W Rn (uB D r u₀,y) = 1) ∧
      (∀ F : ℝ × ℝ → ℝ, (∫ q in Q, F q) =
        ∫ q in W, partialV W Rn q * F (flowMap Rn q)) ∧
      (∀ q ∈ W, partialU W Rn q = -(gb (flowMap Rn q)) / 2 ∧
        partialU W (partialV W Rn) q =
          -(1 / 2) * partialV U gb (flowMap Rn q) * partialV W Rn q) := by
  dsimp only
  let V := timeLabelMap D r '' (P \ centerLine)
  let U := bondiImage D r (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let ρ := straighteningRadius D P r
  let f := fun v => r (u₀,v)
  let fp := fun v => partialV D r (u₀,v)
  let I := Icc c p.2
  let A := Icc (uB D r 0) (uB D r p.1) ×ˢ I
  let W := radiusRelabelMap f '' A
  let Q := flowMap ρ '' A
  let Rn := radiusLabelFlow f I ρ
  let ψ := straighteningInverse D P r
  have hinc : A ⊆ V := (normalized_generator_rectangle hΛ h hP hpast hv hSU hp hc hcv).1
  have hpT := h.2.1 (hP hp.1)
  have hdiag := diagonal_mem h hP hpast hp.1
  have h0 : ((0 : ℝ),0) ∈ P := hpast p hp.1 (0,0)
    ⟨le_rfl,le_rfl,hpT.1.trans (hpT.2.1.trans hpT.2.2)⟩ hpT.1 (hpT.1.trans hpT.2.1)
  have hm := (normalizedTime_regular h hP hpast hv).1
  have htime : uB D r 0 < uB D r p.1 := hm h0 hdiag hp0
  have huA : UniqueDiffOn ℝ A := (uniqueDiffOn_Icc htime).prod (uniqueDiffOn_Icc hcv)
  obtain ⟨hf,hfd,hfp,hinit⟩ := initialRadius_regular_at hΛ h hP hpast hv hp hc hcv hu₀
  obtain ⟨hb,hl,hr,hχ,hψ⟩ := straightening_regular hΛ h hP hpast hv
  have hρ : ContDiffOn ℝ 2 ρ V := hχ.snd
  have hρd := hρ.differentiableOn (by norm_num)
  have hbA : BijOn (flowMap ρ) A Q := ⟨mapsTo_image _ _,hb.injOn.mono hinc,surjOn_image _ _⟩
  have hpartsU : ∀ q ∈ A, partialU A ρ q = partialU V ρ q :=
    fun q hq => Model2.partialU_subset hinc huA hq (hρd q (hinc hq))
  have hpartsR : ∀ q ∈ A, partialV A ρ q = partialV V ρ q :=
    fun q hq => Model2.partialV_subset hinc huA hq (hρd q (hinc hq))
  have hJ : ∀ q ∈ A, 0 < partialV A ρ q := by
    intro q hq
    rw [hpartsR q hq]
    exact (straightening_partials hΛ h hP hpast hv hSU q (hinc hq)).2.2
  have hflow : ∀ q ∈ A, partialU A ρ q = -(gb (flowMap ρ q)) / 2 := by
    intro q hq
    rw [hpartsU q hq]
    exact (straightening_partials hΛ h hP hpast hv hSU q (hinc hq)).1
  obtain ⟨hRc,hRb,-,hRJ,hRf⟩ := radiusLabelFlow_regular hcv hf hfd hfp huA
    (fun q hq => hq.2) (hρ.mono hinc) hbA hJ hflow
  have hWU := radiusRelabel_uniqueDiffOn huA (fun q hq => hq.2) hfd hfp
  have hQinc : Q ⊆ U := (image_mono hinc).trans (image_subset_iff.mpr hb.mapsTo)
  have hψm : MapsTo ψ Q A := by
    rintro q ⟨z,hz,rfl⟩
    change straighteningInverse D P r (flowMap (straighteningRadius D P r) z) ∈ A
    rw [hl (hinc hz)]
    exact hz
  obtain ⟨hNl,hNr,hNic⟩ := radiusLabelFlow_inverse hcv hf hfd hfp (fun q hq => hq.2)
    (hψ.mono hQinc) hψm (hl.mono hinc) (hr.mono hQinc)
  have hu₀P : (u₀,u₀) ∈ P := by
    exact hpast p hp.1 (u₀,u₀) ⟨hu₀.1,le_rfl,hu₀.2.trans (hpT.2.1.trans hpT.2.2)⟩ hu₀.2
      (hu₀.2.trans hpT.2.1)
  have hs0 : uB D r u₀ ∈ Icc (uB D r 0) (uB D r p.1) :=
    ⟨hm.monotoneOn h0 hu₀P hu₀.1,hm.monotoneOn hu₀P hdiag hu₀.2⟩
  have hinitA : ∀ x ∈ I, (uB D r u₀,x) ∈ A ∧ ρ (uB D r u₀,x) = f x := by
    intro x hx
    exact ⟨⟨hs0,hx⟩,hinit x hx⟩
  have hRi := radiusLabelFlow_initial hcv hf hfd hfp hinitA (hRc.differentiableOn (by norm_num))
  have hfm := (radiusLabel_inverse hcv hf hfd hfp).1
  have hfimage := hf.continuousOn.image_Icc_of_monotoneOn hcv.le hfm.monotoneOn
  have hfc : f c < f p.2 := hfm ⟨le_rfl,hcv.le⟩ ⟨hcv.le,le_rfl⟩ hcv
  have hWeq : W = Icc (uB D r 0) (uB D r p.1) ×ˢ Icc (f c) (f p.2) := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz.1,hfimage ▸ mem_image_of_mem f hz.2⟩
    · intro hq
      obtain ⟨x,hx,he⟩ := hfimage.symm ▸ hq.2
      exact ⟨(q.1,x),⟨hq.1,hx⟩,Prod.ext rfl he⟩
  have hWclosure : W ⊆ closure (interior W) := by
    rw [hWeq,interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
      closure_Ioo htime.ne,closure_Ioo hfc.ne]
  have hgb := (mgPsiRegStepA_geometry hΛ h hP hpast hv hSU).1.of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hliu := flowMap_liouville_within hWU (bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv)
    hRc hgb (fun q hq => hQinc (hRb.mapsTo hq)) hRf
  refine ⟨hRc,hRb,hNl,hNr,hNic,⟨DoubleNull.contDiffOn_partialV (n := 1) hRc hWU,?_⟩,hRi,?_,?_⟩
  · intro q hq
    exact ⟨hRJ q hq,flowMap_det (hWU q hq) (hRc.differentiableOn (by norm_num) q hq)⟩
  · intro F
    change (∫ q in Q, F q) = ∫ q in W, partialV W Rn q * F (flowMap Rn q)
    change BijOn (flowMap Rn) W Q at hRb
    rw [← hRb.image_eq]
    apply flowMap_change_variables
    · rw [hWeq]
      exact measurableSet_Icc.prod measurableSet_Icc
    · exact hWU
    · exact hRc.differentiableOn (by norm_num)
    · exact hRb.injOn
    · exact hRJ
  · intro q hq
    exact ⟨hRf q hq,hliu q hq (hWclosure hq)⟩

end CriticalCollapse.Mgp282
