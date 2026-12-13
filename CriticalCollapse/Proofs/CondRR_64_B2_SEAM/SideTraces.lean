module

public import CriticalCollapse.Proofs.RrChainC.CorrectedOutgoingJets
public import CriticalCollapse.Proofs.RrChainC.SeamMixedLapsePullback
public import CriticalCollapse.Proofs.RrChainC.CorrectedBondiTraces

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull RrChainC
open scoped Topology

set_option autoImplicit false

/-- Move a within-side trace through an outgoing chart. The base point
only needs to lie in the chart interval, so open sides are allowed. -/
theorem rr64b2Seam_tendsto_imageSide
    {B D : Set (ℝ × ℝ)} {J K : Set ℝ} {F Fi : ℝ → ℝ}
    (C : IsNullReparam 4 id id F Fi univ univ J K B D)
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {y : ℝ} (hp : p.2 ∈ J)
    (hf : Tendsto (fun q : ℝ × ℝ => f (q.1,F q.2)) (𝓝[B] p) (𝓝 y)) :
    Tendsto f (𝓝[D] (p.1,F p.2)) (𝓝 y) := by
  let w := fun q : ℝ × ℝ => (q.1,Fi q.2)
  let A : Set (ℝ × ℝ) := Prod.snd ⁻¹' K
  have hw : ContinuousOn w A := continuousOn_fst.prodMk
    (C.hg.contDiffOn_inv.continuousOn.comp continuousOn_snd (fun _ hq => hq))
  have hD : D ⊆ A := fun _ hq => (C.mem hq).2.2.2
  have hMaps : MapsTo w D B := fun q hq => (C.mem hq).1
  have hpA : (p.1,F p.2) ∈ A := C.hg.mapsTo hp
  have hwP : w (p.1,F p.2) = p := Prod.ext rfl (C.hg.leftInvOn hp)
  have hT := ((hw _ hpA).mono hD).tendsto_nhdsWithin hMaps
  rw [hwP] at hT
  apply (hf.comp hT).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact congrArg f (C.mem hq).2.1

/-- Joint one-sided limits in the corrected chart, at any power-strip
point on the seam. The same statement applies to a closed side. -/
theorem rr64b2Seam_correctedSideTraces
    {E B D : Set (ℝ × ℝ)} {J K Wide : Set ℝ} {F Fi H : ℝ → ℝ}
    {Ω r φ ΩHat rHat φHat : ℝ × ℝ → ℝ} {Λ : ℝ}
    (C : IsNullReparam 4 id id F Fi univ univ J K B D)
    (hSub : B ⊆ E) (hB : UniqueDiffOn ℝ B)
    (hWide : UniqueDiffOn ℝ Wide) (hJ : J ⊆ Wide)
    (hMap : MapsTo Prod.snd E Wide) (hH : ContDiffOn ℝ 1 H Wide)
    (hHSide : ContDiffOn ℝ 3 H J)
    (hJac : ∀ y ∈ J, derivWithin F J y = Real.exp (H y))
    (hSol : IsDoubleNullSolution 3 Λ E Ω r φ)
    (hCorrected : IsDoubleNullSolution 3 Λ D ΩHat rHat φHat)
    (hDense : D ⊆ closure (interior D))
    (hrHat : ∀ q ∈ B, rHat (q.1,F q.2) = r q)
    (hφHat : ∀ q ∈ B, φHat (q.1,F q.2) = φ q)
    (hLHat : ∀ q ∈ B, Real.log (ΩHat (q.1,F q.2)) = Real.log (Ω q)-H q.2)
    {p : ℝ × ℝ} (hp : p ∈ E) (hpJ : p.2 ∈ J) (hZero : derivWithin H J p.2 = 0) :
    let L := fun q => Real.log (Ω q)
    let LHat := fun q => Real.log (ΩHat q)
    let g := Real.exp (-H p.2)
    let η := iteratedDerivWithin 2 H J p.2
    let qHat := (p.1,F p.2)
    let leap := g^2*(((partialV E)^[2] L) p-η)
    let radius := g^3*(((partialV E)^[3] r) p-η*partialV E r p)
    let scalar := Real.sqrt (r p)*g^3*(((partialV E)^[3] φ) p-η*partialV E φ p)
    let mixed := g^2*(partialV E (partialV E (partialU E L)) p -
      derivWithin H Wide p.2*partialV E (partialU E L) p)
    Tendsto ((partialV D)^[2] LHat) (𝓝[D] qHat) (𝓝 leap) ∧
    Tendsto ((partialV D)^[3] rHat) (𝓝[D] qHat) (𝓝 radius) ∧
    Tendsto (fun q => Real.sqrt (rHat q)*((partialV D)^[3] φHat) q)
      (𝓝[D] qHat) (𝓝 scalar) ∧
    Tendsto (partialU D ((partialV D)^[2] LHat)) (𝓝[D] qHat) (𝓝 mixed) ∧
    (qHat ∈ D →
      ((partialV D)^[2] LHat) qHat = leap ∧ ((partialV D)^[3] rHat) qHat = radius ∧
      Real.sqrt (rHat qHat)*((partialV D)^[3] φHat) qHat = scalar ∧
      partialU D ((partialV D)^[2] LHat) qHat = mixed) := by
  intro L LHat g η qHat leap radius scalar mixed
  have hE := hSol.2.1
  have hL : ContDiffOn ℝ 3 L E := hSol.2.2.1.log
    (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  have hr : ContDiffOn ℝ 3 r E := hSol.2.2.2.1.of_le (by norm_num)
  have hφ := hSol.2.2.2.2.1
  have hLc : ContDiffOn ℝ 3 LHat D := hCorrected.2.2.1.log
    (fun q hq => (hCorrected.2.2.2.2.2.1 q hq).ne')
  have hη : η = derivWithin (derivWithin H J) J p.2 := by
    change iteratedDerivWithin (1+1) H J p.2 = _
    rw [iteratedDerivWithin_succ, show (1 : ℕ) = 0+1 by rfl,
      iteratedDerivWithin_succ,iteratedDerivWithin_zero]
  have tL := rr64b2Seam_lapseSecondJointTrace (LHat := LHat) C hSub hE hB hHSide hJac hL hLHat hp hpJ
  have tR := (rr64b2Seam_outgoingJointTraces C hSub hE hB (hHSide.of_le (by norm_num))
    hJac hr hrHat hp hpJ).2
  have tφ := (rr64b2Seam_outgoingJointTraces C hSub hE hB (hHSide.of_le (by norm_num))
    hJac hφ hφHat hp hpJ).2
  have tSqrt : Tendsto (fun q : ℝ × ℝ => Real.sqrt (rHat (q.1,F q.2)))
      (𝓝[B] p) (𝓝 (Real.sqrt (r p))) :=
    (((hr.continuousOn.sqrt p hp).mono hSub).tendsto.congr'
      (Eventually.mono self_mem_nhdsWithin fun q hq => congrArg Real.sqrt (hrHat q hq).symm))
  have tM := rr64b2Seam_mixedLapseJointTrace (Lhat := LHat) C hSub hE hB hWide hJ hMap hH hL hJac hLHat hp
  have hTL : Tendsto ((partialV D)^[2] LHat) (𝓝[D] qHat) (𝓝 leap) := by
    apply rr64b2Seam_tendsto_imageSide C hpJ
    simpa only [leap,g,hη,hZero,zero_mul,sub_zero,Function.iterate_succ_apply',
      Function.iterate_zero_apply] using tL
  have hTR : Tendsto ((partialV D)^[3] rHat) (𝓝[D] qHat) (𝓝 radius) := by
    apply rr64b2Seam_tendsto_imageSide C hpJ
    simpa [radius,g,hη,hZero,sub_eq_add_neg] using tR
  have hTS : Tendsto (fun q => Real.sqrt (rHat q)*((partialV D)^[3] φHat) q)
      (𝓝[D] qHat) (𝓝 scalar) := by
    apply rr64b2Seam_tendsto_imageSide C hpJ
    simpa [scalar,g,hη,hZero,sub_eq_add_neg,mul_assoc] using tSqrt.mul tφ
  have hComm := Calc.iterate_partialV_partialU_comm hCorrected.2.1 hDense 2
    (by exact hLc)
  have hTM : Tendsto (partialU D ((partialV D)^[2] LHat)) (𝓝[D] qHat) (𝓝 mixed) := by
    apply (rr64b2Seam_tendsto_imageSide C hpJ tM).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq using hComm hq
  refine ⟨hTL,hTR,hTS,hTM,?_⟩
  intro hq
  have : (𝓝[D] qHat).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hq)
  have hD := hCorrected.2.1
  have hCL := (Calc.contDiffOn_iterate_partialV hD 2 1 hLc).continuousOn
  have hCR := (Calc.contDiffOn_iterate_partialV hD 3 1 hCorrected.2.2.2.1).continuousOn
  have hCS := hCorrected.2.2.2.1.continuousOn.sqrt.mul
    (Calc.contDiffOn_iterate_partialV hD 3 0 hCorrected.2.2.2.2.1).continuousOn
  have hCM := (contDiffOn_partialU (n := 0)
    (by simpa using Calc.contDiffOn_iterate_partialV hD 2 1 hLc) hD).continuousOn
  exact ⟨tendsto_nhds_unique (hCL qHat hq).tendsto hTL,
    tendsto_nhds_unique (hCR qHat hq).tendsto hTR,
    tendsto_nhds_unique (hCS qHat hq).tendsto hTS,
    tendsto_nhds_unique (hCM qHat hq).tendsto hTM⟩

end CriticalCollapse.Cond
