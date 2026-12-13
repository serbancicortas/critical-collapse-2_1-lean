module

public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteTraceTransfer
public import CriticalCollapse.Proofs.RrChainD.AmbientNullJets

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData LocRi191 DoubleNull

/-- RR64B-CLOSE §§4.3–4.5. The finite Region I uniqueness comparison
identifies the first logarithmic lapse derivatives and the second
incoming radius derivative with those of the ambient mixed solution.
The equality includes the entire matching edge. -/
theorem rr64b1_finiteTraceJets {Λ uIn t c eps X : ℝ}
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
    ∀ p ∈ I,
      partialU M.domain (fun q => Real.log (M.lapse q)) p =
        partialU I (fun q => Real.log (Ω q)) p ∧
      partialV M.domain (fun q => Real.log (M.lapse q)) p =
        partialV I (fun q => Real.log (Ω q)) p ∧
      partialU M.domain (partialU M.domain M.radius) p =
        partialU I (partialU I r) p := by
  intro I hCov hCentreM hSol hCentre hTrace hSlope
  have hRows := rr64b1_finiteTraceTransfer hΛ ht hIn hTop M hCov hCentreM hSol hCentre hTrace hSlope
  have hLog : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) I :=
    hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have hLogM : ContDiffOn ℝ 3 (fun q => Real.log (M.lapse q)) M.domain :=
    M.solution.2.2.1.log (fun p hp => (M.solution.2.2.2.2.2.1 p hp).ne')
  have hLogEq : EqOn (fun q => Real.log (M.lapse q)) (fun q => Real.log (Ω q)) I :=
    fun p hp => congrArg Real.log (hRows p hp).1
  have hMu : ContDiffOn ℝ 1 (partialU M.domain M.radius) M.domain :=
    contDiffOn_partialU (n := 1) (M.solution.2.2.2.1.of_le (by norm_num)) M.solution.2.1
  have hRu : ContDiffOn ℝ 1 (partialU I r) I :=
    contDiffOn_partialU (n := 1) (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1
  have hRuEq : EqOn (partialU M.domain M.radius) (partialU I r) I :=
    fun p hp => (hRows p hp).2.2.2.1
  have hIncomingLog := strip2G_ambientIncomingJet hCov (show I ⊆ I from Subset.rfl) hSol.2.1
    (hLogM.differentiableOn (by norm_num)) (hLog.differentiableOn (by norm_num)) hLogEq
  have hOutgoingLog := strip2G_ambientOutgoingJets (n := 3) (k := 1) hCov
    (show I ⊆ I from Subset.rfl) M.solution.2.1 hSol.2.1 hSol.2.1 hLogM hLog hLogEq (by norm_num)
  have hIncomingRadius := strip2G_ambientIncomingJet hCov (show I ⊆ I from Subset.rfl) hSol.2.1
    (hMu.differentiableOn (by norm_num)) (hRu.differentiableOn (by norm_num)) hRuEq
  intro p hp
  exact ⟨hIncomingLog hp,by simpa only [Function.iterate_one] using hOutgoingLog hp,hIncomingRadius hp⟩

end CriticalCollapse.RrChainD
