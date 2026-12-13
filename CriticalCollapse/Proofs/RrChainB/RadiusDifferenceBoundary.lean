module

public import CriticalCollapse.Proofs.RrChainB.SourceOutgoing

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps GammaCe

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 section 2.4): both radius
first differences vanish at the centre, and the outgoing first difference
vanishes on the complete prescribed cone. The incoming centre value
follows by differentiating the actual zero diagonal radius trace. -/
theorem rr63Dc2I2_radiusDifferenceBoundary {a b eps L lo : ℝ}
    (S : NonCollapsingSolutionData a b eps L)
    (hsub : S.domainEps ⊆ S.domain)
    {gB gE : ℝ → ℝ}
    (hdB : HasCenterData S.domain gB S.OmegaSq S.radius S.phi)
    (hdE : HasCenterData S.domainEps gE S.OmegaEpsSq S.radiusEps S.phiEps)
    (hlo : lo < a)
    (hcenter : ∀ s ∈ Icc lo a, (s,s) ∈ S.domainEps) :
    (∀ s ∈ Icc lo a,
      partialU S.domainEps (radiusDifference S.radius S.radiusEps) (s,s) = 0 ∧
      partialV S.domainEps (radiusDifference S.radius S.radiusEps) (s,s) = 0) ∧
    (∀ v ∈ Icc a b,
      partialV S.domainEps (radiusDifference S.radius S.radiusEps) (a,v) = 0) := by
  let D := S.domainEps
  let dr := radiusDifference S.radius S.radiusEps
  have hrB : DifferentiableOn ℝ S.radius S.domain :=
    S.solution.2.2.2.1.differentiableOn (by norm_num)
  have hrE : DifferentiableOn ℝ S.radiusEps D :=
    S.solutionEps.2.2.2.1.differentiableOn (by norm_num)
  have hdr : DifferentiableOn ℝ dr D := hrE.sub (hrB.mono hsub)
  have eV (p : ℝ × ℝ) (hp : p ∈ D) :
      partialV D dr p = partialV D S.radiusEps p-partialV S.domain S.radius p := by
    change partialV S.domainEps (fun q => S.radiusEps q-S.radius q) p = _
    rw [partialV_sub (S.solutionEps.2.1 p hp) (hrE p hp) ((hrB.mono hsub) p hp),
      Model2.partialV_subset hsub S.solutionEps.2.1 hp (hrB p (hsub hp))]
  have hz (s : ℝ) (hs : s ∈ Icc lo a) : dr (s,s) = 0 := by
    dsimp only [dr,radiusDifference]
    rw [(hdE.1 (s,s) (hcenter s hs)).2.mpr rfl,
      (hdB.1 (s,s) (hsub (hcenter s hs))).2.mpr rfl,sub_self]
  constructor
  · intro s hs
    have hp := hcenter s hs
    have hv : partialV D dr (s,s) = 0 := by
      rw [eV (s,s) hp,(hdE.2 (s,s) hp rfl).1,
        (hdB.2 (s,s) (hsub hp) rfl).1,sub_self]
    have ht := J0c.hasDerivWithinAt_diagonal (hdr (s,s) hp) hcenter
    have ht0 : HasDerivWithinAt (fun t => dr (t,t)) 0 (Icc lo a) s :=
      (hasDerivWithinAt_const s (Icc lo a) (0 : ℝ)).congr hz (hz s hs)
    have H := (uniqueDiffOn_Icc hlo s hs).eq_deriv _ ht ht0
    exact ⟨by change partialU D dr (s,s) = 0; linarith only [H,hv],hv⟩
  · intro v hv
    rw [eV (a,v) (S.coneEps v hv),S.dRadius_eq hv,sub_self]

end CriticalCollapse.RrChainB
