module

public import CriticalCollapse.Proofs.RrChainC.StripPhysicalSeam
public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry
public import CriticalCollapse.Proofs.Prio12.FirstStripTestPast
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA DoubleNull Elem GammaCe Geom LocRi191 NCData Rrx294

/-- STRIP2-B (STRIP2-CLOSE §2.10). The covered mixed development
supplies the four physical incoming reads, using precisely the first
partials on the actual first-strip domain before the seam. -/
theorem strip2B_prescribedSeam {n : ℕ} (hn : 1 ≤ n)
    {c Λ eps uIn vStar V0 : ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hce : cEps c eps ≠ 0) (hu : uIn < uEps eps)
    (hsmall : curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) < 1)
    (htv : uEps eps < epsilonSeam c Λ eps)
    (hv : epsilonSeam c Λ eps < vStar) (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ} :
    let t := uEps eps
    let v := epsilonSeam c Λ eps
    let V := epsilonVSeam n c Λ eps
    let H := bnc01CommonCoordinate n vStar
    let X := H V0
    let S := firstStrip c Λ uIn eps
    let Q := kM uIn t v
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a Ωd rd φd),
    Q ⊆ d.domain →
    IsDoubleNullSolution 3 Λ S d.lapse d.radius d.scalar →
    ∀ (I : NonCollapsingInteriorData t eps Λ),
    (∀ p ∈ d.domain, p.2 ≤ v → p ∈ I.domainEps ∧ I.OmegaEpsSq p = d.lapse p ∧
      I.radiusEps p = d.radius p ∧ I.phiEps p = d.scalar p) →
    let K := fun p : ℝ × ℝ => (p.1,H p.2)
    let D := strip2 uIn t V ∩ K ⁻¹' d.domain
    let Ω := fun p => d.lapse (K p)*derivWithin H (Icc V 0) p.2
    let r := d.radius ∘ K
    let φ := d.scalar ∘ K
    S ⊆ I.domainEps ∧ IsDoubleNullSolution 3 Λ S I.OmegaEpsSq I.radiusEps I.phiEps ∧
    EqOn I.OmegaEpsSq d.lapse S ∧ EqOn I.radiusEps d.radius S ∧ EqOn I.phiEps d.scalar S ∧
    (kM uIn t X ∩ {p : ℝ × ℝ | p.2 ≤ H V}) ⊆ d.domain ∧
    ∀ u ∈ Icc uIn t, r (u,V) = I.radiusEps (u,v) ∧
      partialU D r (u,V) = partialU S I.radiusEps (u,v) ∧
      partialU D φ (u,V) = partialU S I.phiEps (u,v) ∧
      Ω (u,V)/partialV D r (u,V) = I.OmegaEpsSq (u,v)/partialV S I.radiusEps (u,v) := by
  intro t v V H X S Q d hQ hS I hInt K D Ω r φ
  have hSQ : S ⊆ Q := (Prio12.rr64b1_firstStripInMixed hΛ he hce hu.le hsmall le_rfl).1
  have hOn : ∀ p ∈ S, p ∈ I.domainEps ∧ I.OmegaEpsSq p = d.lapse p ∧
      I.radiusEps p = d.radius p ∧ I.phiEps p = d.scalar p :=
    fun p hp => hInt p (hQ (hSQ hp)) (hSQ hp).2.2.2
  have hO : EqOn I.OmegaEpsSq d.lapse S := fun p hp => (hOn p hp).2.1
  have hR : EqOn I.radiusEps d.radius S := fun p hp => (hOn p hp).2.2.1
  have hP : EqOn I.phiEps d.scalar S := fun p hp => (hOn p hp).2.2.2
  have hSolQ := Model2.isDoubleNullSolution_mono d.solution hQ
    (Prio12.rr64b1_mixedPast_uniqueDiff hu (hu.trans htv))
  have hHV : H V = v := bnc01_common_centre hn hStar hv.le
  have hTop : H 0 ≤ X := (bnc01_common_smooth hn hStar).2.1.monotone hV0
  have hTrace := strip2B_physicalSeamIdentification hn d hu htv hv hStar hTop hSolQ hQ
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨fun p hp => (hOn p hp).1,GarfProv.solution_congr hO hR hP hS,hO,hR,hP,?_,?_⟩
  · intro p hp
    exact hQ ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hHV ▸ hp.2⟩
  · intro u huI
    have hpS := strip2Z0_incomingInFirstStrip hΛ hce he huI
    have hpQ := hSQ hpS
    have hrDiff := hSolQ.2.2.2.1.differentiableOn (by norm_num) _ hpQ
    have hφDiff := hSolQ.2.2.2.2.1.differentiableOn (by norm_num) _ hpQ
    obtain ⟨_,hr,huR,huP,_,hγ⟩ := hTrace u huI
    change partialU D r (u,V) = partialU Q d.radius (u,v) at huR
    change partialU D φ (u,V) = partialU Q d.scalar (u,v) at huP
    change Ω (u,V)/partialV D r (u,V) = d.lapse (u,v)/partialV Q d.radius (u,v) at hγ
    refine ⟨hr.trans (hR hpS).symm,?_,?_,?_⟩
    · rw [huR,partialU_congr hR hpS,Model2.partialU_subset hSQ hS.2.1 hpS hrDiff]
    · rw [huP,partialU_congr hP hpS,Model2.partialU_subset hSQ hS.2.1 hpS hφDiff]
    · rw [hγ,hO hpS,partialV_congr hR hpS,Model2.partialV_subset hSQ hS.2.1 hpS hrDiff]

end CriticalCollapse.RrChainC
