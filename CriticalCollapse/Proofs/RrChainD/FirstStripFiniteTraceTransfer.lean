module

public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
public import CriticalCollapse.Proofs.LocRi191.RegionPast
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData LocRi191 RrChainA DoubleNull

/-- Graph node RR-64-B1 (RR64B-CLOSE §3.1). The covered Region I
part of the mixed development inherits the reference Region I fields
and first jets when the prescribed outgoing traces agree. This
transfer uses the finite Region I domain and its within derivatives. -/
theorem rr64b1_finiteTraceTransfer {Λ uIn t c eps X : ℝ}
    (hΛ : Λ < 0) (ht : t < 0) (hIn : uIn ≤ t) (hTop : t < vCurveEps c Λ eps t)
    {a : ℝ → ℝ} {Ωdata rdata φdata : ℝ × ℝ → ℝ}
    (M : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a Ωdata rdata φdata)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let I := regionIEps uIn t c Λ eps
    I ⊆ M.domain →
    HasCenterData M.domain a M.lapse M.radius M.scalar →
    IsDoubleNullSolution 3 Λ I Ω r φ →
    HasCenterData I a Ω r φ →
    (∀ v ∈ Icc t (vCurveEps c Λ eps t),
      M.radius (t,v) = r (t,v) ∧ M.scalar (t,v) = φ (t,v)) →
    (∀ v ∈ Icc t (vCurveEps c Λ eps t), 0 < partialV I r (t,v)) →
    ∀ p ∈ I, M.lapse p = Ω p ∧ M.radius p = r p ∧ M.scalar p = φ p ∧
      partialU M.domain M.radius p = partialU I r p ∧
      partialV M.domain M.radius p = partialV I r p ∧
      partialU M.domain M.scalar p = partialU I φ p ∧
      partialV M.domain M.scalar p = partialV I φ p := by
  intro I hCov hCentreM hSol hCentre hTrace hSlope
  have hSolI := Model2.isDoubleNullSolution_mono M.solution hCov hSol.2.1
  have hSolM : IsDoubleNullSolution 2 Λ M.domain M.lapse M.radius M.scalar := by
    obtain ⟨_,hD,hΩ,hr,hφ,hpos,hEq⟩ := M.solution
    exact ⟨by norm_num,hD,hΩ.of_le (by norm_num),hr.of_le (by norm_num),
      hφ.of_le (by norm_num),hpos,hEq⟩
  have hCentreI := hasCenterData_restrict hSolM hCentreM hCov hSol.2.1
  have hEq := r63b4_prescribedRegionI_eq hΛ ht hIn hTop hSolI hSol hCentreI hCentre
    (fun v hv => (hTrace v hv).1) (fun v hv => (hTrace v hv).2) hSlope
  have hR : EqOn M.radius r I := fun p hp => (hEq p hp).2.1
  have hF : EqOn M.scalar φ I := fun p hp => (hEq p hp).2.2
  intro p hp
  have hr := (M.solution.2.2.2.1.differentiableOn (by norm_num)) p (hCov hp)
  have hφ := (M.solution.2.2.2.2.1.differentiableOn (by norm_num)) p (hCov hp)
  exact ⟨(hEq p hp).1,hR hp,hF hp,
    (Model2.partialU_subset hCov hSol.2.1 hp hr).symm.trans (partialU_congr hR hp),
    (Model2.partialV_subset hCov hSol.2.1 hp hr).symm.trans (partialV_congr hR hp),
    (Model2.partialU_subset hCov hSol.2.1 hp hφ).symm.trans (partialU_congr hF hp),
    (Model2.partialV_subset hCov hSol.2.1 hp hφ).symm.trans (partialV_congr hF hp)⟩

end CriticalCollapse.RrChainD
