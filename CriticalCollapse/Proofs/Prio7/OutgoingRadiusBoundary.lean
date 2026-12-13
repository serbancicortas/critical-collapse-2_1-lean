module

public import CriticalCollapse.Proofs.Prio7.IncomingRadius
public import CriticalCollapse.Proofs.RrChainB.RadiusDifferenceBoundary
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps GammaCe

/-- Graph node RR-63-DB, second D2r (RR-63D-64C1 section 1.5):
the actual second outgoing radius difference has zero data at both
possible backward transport endpoints. At the centre this is Lemma J;
on the prescribed cone it follows by tangentially differentiating the
complete first radius data equality, including the one-sided endpoints. -/
theorem rr63Db_secondRadiusBoundary {a b eps L lo : ℝ}
    (S : NonCollapsingSolutionData a b eps L)
    (hsub : S.domainEps ⊆ S.domain)
    {gB gE : ℝ → ℝ}
    (hdB : HasCenterData S.domain gB S.OmegaSq S.radius S.phi)
    (hdE : HasCenterData S.domainEps gE S.OmegaEpsSq S.radiusEps S.phiEps)
    (hlo : lo < a) (hab : a < b)
    (hcenter : ∀ s ∈ Icc lo a, (s,s) ∈ S.domainEps)
    (hdiag : ∀ s : ℝ, (s,s) ∈ S.domainEps →
      UniqueDiffWithinAt ℝ {t : ℝ | (t,t) ∈ S.domainEps} s)
    (hpi : ∀ s ∈ Icc lo a, (s,s) ∈ closure (interior S.domainEps)) :
    let D := S.domainEps
    let dr := radiusDifference S.radius S.radiusEps
    (∀ s ∈ Icc lo a, partialV D (partialV D dr) (s,s) = 0) ∧
      (∀ v ∈ Icc a b, partialV D (partialV D dr) (a,v) = 0) := by
  intro D dr
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hsE := S.solutionEps
  have hsB2 : IsDoubleNullSolution 2 L S.domain S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,S.solution.2.1,S.solution.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.2.1.of_le (by norm_num),S.solution.2.2.2.2.2⟩
  have hBe := LocRi191.hasCenterData_restrict hsB2 hdB hsub hsE.2.1
  have hD := hsE.2.1
  have hrdB : ContDiffOn ℝ 2 S.radius D := hsB.2.2.2.1.of_le (by norm_num)
  have hrdE : ContDiffOn ℝ 2 S.radiusEps D := hsE.2.2.2.1.of_le (by norm_num)
  constructor
  · intro s hs
    have hp := hcenter s hs
    have jets {O r phi : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
        (h : IsDoubleNullSolution 3 L D O r phi) (hd : HasCenterData D g O r phi) :
        partialV D (partialV D r) (s,s) = 0 :=
      (Alg30.rr63Dc2J0_radiusJet h.2.1
        (h.2.2.2.1.of_le (by norm_num)) hdiag (hpi s hs) hp
        (fun t ht => (hd.1 (t,t) ht).2.mpr rfl)
        (fun t ht => (hd.2 (t,t) ht rfl).1)
        (h.2.2.2.2.2.2 (s,s) hp).2.1).2.2.1
    have heq : EqOn (partialV D dr)
        (fun q => partialV D S.radiusEps q-partialV D S.radius q) D := by
      intro q hq
      exact partialV_sub (hD q hq)
        (hrdE.differentiableOn (by norm_num) q hq)
        (hrdB.differentiableOn (by norm_num) q hq)
    rw [partialV_congr heq hp,partialV_sub (hD (s,s) hp)
      (differentiableWithinAt_partialV hrdE hD hp)
      (differentiableWithinAt_partialV hrdB hD hp),jets hsE hdE,jets hsB hBe,sub_self]
  · intro v hv
    have hzero := (RrChainB.rr63Dc2I2_radiusDifferenceBoundary
      S hsub hdB hdE hlo hcenter).2
    have hder := LocPos.hasDerivWithinAt_sliceV
      (differentiableWithinAt_partialV (hrdE.sub hrdB) hD (S.coneEps v hv))
      S.coneEps
    have hzero' : HasDerivWithinAt (fun t => partialV D dr (a,t)) 0 (Icc a b) v :=
      (hasDerivWithinAt_const v (Icc a b) (0 : ℝ)).congr hzero (hzero v hv)
    exact (uniqueDiffOn_Icc hab v hv).eq_deriv _ hder hzero'

end CriticalCollapse.Prio7
