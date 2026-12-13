module

public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk
public import CriticalCollapse.Proofs.LocRi191.Backward
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.EpsChainB.PowerChartRadialJets
public import CriticalCollapse.Proofs.EpsChainB.FirstStripContinuationBoundary
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover
public import CriticalCollapse.Proofs.RrChainA.ClippedClosure

@[expose] public section

namespace CriticalCollapse.Prio4
open Set NCData Elem Geom LocRi191 Riixi300 RrChainC RrChainD Rrx294 EpsChainB

/-- RR-64-B1, GT-CONT §2.9 and RR64B-CLOSE §3.1. The part of the first
strip covered by the mixed development has unique within derivatives in
both the physical coordinates and the power coordinates used for the energies.
This applies while the mixed continuation still covers only part of the strip. -/
theorem firstStrip_coveredUniqueDiff {k : ℕ} {c Λ uIn eps X : ℝ}
    {a₀ : ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM uIn (uEps eps) X)
      (dataM uIn (uEps eps) X) centerLine a₀ Ω₀ r₀ φ₀)
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) (hu : uIn < uEps eps)
    (hS : firstStrip c Λ uIn eps ⊆ kM uIn (uEps eps) X) :
    let B := firstStrip c Λ uIn eps ∩ d.domain
    let F := fun p : ℝ × ℝ => (p.1, negativePowerChart (1-(cEps c eps)^2) p.2)
    UniqueDiffOn ℝ B ∧ UniqueDiffOn ℝ (F '' B) := by
  intro B F
  obtain ⟨hStrip,hCurve,_⟩ := rr64b1_realIndexFirstStrip hΛ he hd (uIn := uIn)
  let t := uEps eps
  let v := epsilonSeam c Λ eps
  have hvEq : v = vCurve (cEps c eps) Λ t := hCurve t
  have ht : t < 0 := uEps_neg he
  have hv : v < 0 := hvEq.symm ▸ xi_vCurve_neg_of_neg hd hΛ ht
  have hInv : uCurve (cEps c eps) Λ v = t := by
    rw [hvEq, Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ ht]
  have hlt : uIn < uCurve (cEps c eps) Λ v := hInv.symm ▸ hu
  have hp : (uIn,v) ∈ regionII (cEps c eps) Λ uIn :=
    ⟨le_rfl,hu.trans ht,(xi_vCurve_le_iff_le_uCurve hd hΛ (hu.trans ht) hv).2 hlt.le,hv⟩
  have hFull : UniqueDiffOn ℝ (firstStrip c Λ uIn eps) := by
    rw [hStrip]
    exact (regionIIBootXi_calculus hd hΛ hp hlt).1
  obtain ⟨O,hO,hDomain⟩ := d.relativeOpen
  have hB : B = firstStrip c Λ uIn eps ∩ O := by
    change firstStrip c Λ uIn eps ∩ d.domain = _
    rw [hDomain, ← inter_assoc, inter_eq_left.mpr (show firstStrip c Λ uIn eps ∩ O ⊆
      kM uIn (uEps eps) X from inter_subset_left.trans hS)]
  have hUnique : UniqueDiffOn ℝ B := hB.symm ▸ hFull.inter hO
  have hNeg : ∀ q ∈ B, q.2 < 0 :=
    fun q hq => firstStrip_negativeOutgoing hΛ he hd q hq.1
  exact ⟨hUnique,
    (negativePowerChart_nullReparam (sub_pos.mpr ha) hNeg 2).uniqueDiffOn_image
      (by norm_num) hUnique⟩

/-- RR-64-B1, GT-CONT §2.9. The mixed solution restricts to the part
of the first strip it already covers. Its first null derivatives on
that part are the same as on its original mixed domain. -/
theorem firstStrip_coveredSolution {k : ℕ} {c Λ uIn eps X : ℝ}
    {a₀ : ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM uIn (uEps eps) X)
      (dataM uIn (uEps eps) X) centerLine a₀ Ω₀ r₀ φ₀)
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) (hu : uIn < uEps eps)
    (hS : firstStrip c Λ uIn eps ⊆ kM uIn (uEps eps) X) :
    let B := firstStrip c Λ uIn eps ∩ d.domain
    IsDoubleNullSolution k Λ B d.lapse d.radius d.scalar ∧
    ∀ f : ℝ × ℝ → ℝ, DifferentiableOn ℝ f d.domain →
      EqOn (partialU B f) (partialU d.domain f) B ∧
      EqOn (partialV B f) (partialV d.domain f) B := by
  intro B
  have hB : UniqueDiffOn ℝ B := (firstStrip_coveredUniqueDiff d hΛ he hd ha hu hS).1
  have hsub : B ⊆ d.domain := inter_subset_right
  refine ⟨Model2.isDoubleNullSolution_mono d.solution hsub hB, ?_⟩
  intro f hf
  exact ⟨fun _ hp => Model2.partialU_subset hsub hB hp (hf _ (hsub hp)),
    fun _ hp => Model2.partialV_subset hsub hB hp (hf _ (hsub hp))⟩

/-- RR-64-B1, source L.2561 and L.2585. Transfer the already covered
portion of the mixed first strip to the physical power chart and express
the first null derivatives directly in terms of the ambient solution. -/
theorem firstStrip_coveredPowerSolution {k : ℕ} {c Λ uIn eps X : ℝ}
    {a₀ : ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM uIn (uEps eps) X)
      (dataM uIn (uEps eps) X) centerLine a₀ Ω₀ r₀ φ₀)
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) (hu : uIn < uEps eps)
    (hS : firstStrip c Λ uIn eps ⊆ kM uIn (uEps eps) X) :
    let B := firstStrip c Λ uIn eps ∩ d.domain
    let b := 1-(cEps c eps)^2
    let F := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    let w := fun p : ℝ × ℝ => (p.1, negativePowerChart b⁻¹ p.2)
    let T := F '' B
    IsDoubleNullSolution k Λ T
      (fun q => d.lapse (w q)/(b*(-(w q).2)^(b-1))) (d.radius ∘ w) (d.scalar ∘ w) ∧
    ∀ f : ℝ × ℝ → ℝ, DifferentiableOn ℝ f d.domain → ∀ q ∈ B,
      partialU T (f ∘ w) (F q) = partialU d.domain f q ∧
      partialV T (f ∘ w) (F q) = (b*(-q.2)^(b-1))⁻¹*partialV d.domain f q := by
  intro B b F w T
  have hNeg : ∀ q ∈ B, q.2 < 0 :=
    fun q hq => firstStrip_negativeOutgoing hΛ he hd q hq.1
  obtain ⟨hSol,hEq⟩ := firstStrip_coveredSolution d hΛ he hd ha hu hS
  refine ⟨(negativePowerChart_solution_iff (sub_pos.mpr ha) hNeg k).mpr hSol,?_⟩
  intro f hf q hq
  have hsub : B ⊆ d.domain := inter_subset_right
  have h := negativePowerChart_partials (sub_pos.mpr ha) hNeg hSol.2.1 hq
    ((hf q (hsub hq)).mono hsub)
  exact ⟨h.1.trans ((hEq f hf).1 hq),h.2.trans (congrArg _ ((hEq f hf).2 hq))⟩

/-- RR-64-B1, GT-CONT §2.9. The compact source strip lies in the
mixed carrier. The portion covered by the development and the clipped
Region I reference both have unique within-domain derivatives. -/
theorem firstStrip_coveredSourceGeometry {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ (c eps : ℝ), 0 < eps →
      3/4 ≤ (cEps c eps)^2 → (cEps c eps)^2 < 1 →
      ∀ uIn ∈ Ico (-U) 0, ∀ X : ℝ,
      let t := uEps eps
      let S := firstStrip c Λ uIn eps
      let I := regionIEps uIn t c Λ eps
      let RI := regionI (cEps c eps) Λ uIn
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart (1-(cEps c eps)^2) p.2)
      uIn < t → epsilonSeam c Λ eps ≤ X →
      ∀ {k : ℕ} {a₀ : ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ},
      ∀ d : BackwardDevelopment k Λ (kM uIn t X) (dataM uIn t X)
        centerLine a₀ Ω₀ r₀ φ₀,
        S ⊆ kM uIn t X ∧ UniqueDiffOn ℝ (S ∩ d.domain) ∧
        UniqueDiffOn ℝ (F '' (S ∩ d.domain)) ∧ UniqueDiffOn ℝ I ∧ I ⊆ RI ∧
        (∀ u ∈ Icc uIn t, (u,vCurve (cEps c eps) Λ u) ∈ I) := by
  obtain ⟨UC,hUC,HC⟩ := firstStrip_compactPastCover hΛ
  obtain ⟨UB,hUB,HB⟩ := firstStrip_continuationBoundary hΛ
  refine ⟨min UC UB,lt_min hUC hUB,?_⟩
  intro c eps he ha ha' uIn hu X t S I RI F hIn hX k a₀ Ω₀ r₀ φ₀ d
  have huC : uIn ∈ Ico (-UC) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have ht := uEps_neg he
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  obtain ⟨_,hCurve,_,_,_,hPast⟩ := HC c eps he ha uIn huC X hX
  change I ∩ S = curveEps uIn t c Λ eps at hCurve
  have hS : S ⊆ kM uIn t X := fun q hq => hPast.1 (Or.inr hq)
  have hAbove : ∀ q ∈ S, q.1 < q.2 := (HB c eps he ha uIn huB hIn).2
  have hVc (u : ℝ) : vCurveEps c Λ eps u = vCurve (cEps c eps) Λ u :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) u
  have hMatch (u : ℝ) (hu : u ∈ Icc uIn t) :
      (u,vCurve (cEps c eps) Λ u) ∈ I ∩ S := by
    rw [hCurve]
    exact ⟨hu.1,hu.2,(hVc u).symm⟩
  have hA := hAbove _ (hMatch uIn ⟨le_rfl,hIn.le⟩).2
  change uIn < vCurve (cEps c eps) Λ uIn at hA
  rw [← hVc, RrChainA.rrP_curveFormula hd] at hA
  have hAbs : 0 < |uIn| := abs_pos.mpr hu.2.ne
  have hSmall : curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) < 1 := by
    apply (mul_lt_mul_iff_of_pos_right hAbs).mp
    rw [mul_assoc, ← Real.rpow_add_one hAbs.ne',
      show (cEps c eps)^2+1+1 = (cEps c eps)^2+2 by ring,one_mul,abs_of_neg hu.2]
    rw [abs_of_neg hu.2] at hA
    linarith only [hA]
  have hIR : I ⊆ RI := by
    intro p hp
    refine ⟨hp.1,hp.2.1.trans_lt ht,hp.2.2.1,?_⟩
    change p.2 ≤ vCurve (cEps c eps) Λ p.1
    rw [← hVc]
    exact hp.2.2.2
  obtain ⟨hB,hT⟩ := firstStrip_coveredUniqueDiff d hΛ he hd ha' hIn hS
  exact ⟨hS,hB,hT,RrChainA.r63b3_regionIEps_uniqueDiff hIn ht hΛ hd hSmall,
    hIR,fun u hu => (hMatch u hu).1⟩

end CriticalCollapse.Prio4
