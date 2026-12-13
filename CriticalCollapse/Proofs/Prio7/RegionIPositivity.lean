module

public import CriticalCollapse.Proofs.RrChainB.SourceOutgoing

@[expose] public section
namespace CriticalCollapse.Prio7
open Set NCData GammaCe

/-- Graph node RR-63-B(b),(iv) (P63-65-RERUNS, section 3.2,
Step 5): the background outgoing radius derivative is at least one half.
This follows directly from the radius equation and regular centre gauge
on the source Region I, without a bootstrap smallness threshold. -/
theorem rr63B_backgroundOutgoingLower {c K L uIn : ℝ}
    (hK : 0 < K) (hL : L ≤ 0)
    {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 L (Ri211.regionK (c^2) K uIn) O r phi)
    {g : ℝ → ℝ}
    (hd : HasCenterData (Ri211.regionK (c^2) K uIn) g O r phi) :
    ∀ p ∈ Ri211.regionK (c^2) K uIn,
      1/2 ≤ partialV (Ri211.regionK (c^2) K uIn) r p := by
  intro p hp
  have htri := Ri211.riaEs_region_triangle (sq_nonneg c) hK hp
  have hs2 : IsDoubleNullSolution 2 L (Ri211.regionK (c^2) K uIn) O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hseg : ∀ s ∈ Icc p.1 p.2, (s,p.2) ∈ Ri211.regionK (c^2) K uIn :=
    fun s hss => htri ⟨hss.1,hss.2,le_rfl⟩
  exact LocRi191.improveA3_partialV_lower hs2 hL hp.2.2.1 hseg
    (fun s hss => (hd.1 (s,p.2) (hseg s hss)).1)
    (hd.2 (p.2,p.2) (hseg p.2 ⟨hp.2.2.1,le_rfl⟩) rfl).1

/-- Graph node RR-63-B(b),(iv) (P63-65-RERUNS, section 3.2,
Step 5): throughout the actual prescribed epsilon region, the outgoing
radius jet is at least one half and therefore positive. The cone data
come from the background Region I; no background/epsilon-domain inclusion
or extra cone cutoff is required for this conclusion. The remaining
weighted estimates and the upper bound three quarters are separate. -/
theorem rr63B_epsilonOutgoingLower {c K L eps uIn a b : ℝ}
    (hK : 0 < K) (hL : L ≤ 0) (hc : cEps c eps ≠ 0) (ha : a < 0)
    (S : NonCollapsingSolutionData a b eps L)
    (hdomB : S.domain = Ri211.regionK (c^2) K uIn)
    (hdomE : S.domainEps = regionIEps uIn a c L eps)
    (hb : b = vCurveEps c L eps a)
    {gB gE : ℝ → ℝ}
    (hdB : HasCenterData S.domain gB S.OmegaSq S.radius S.phi)
    (hdE : HasCenterData S.domainEps gE S.OmegaEpsSq S.radiusEps S.phiEps) :
    ∀ p ∈ S.domainEps,
      1/2 ≤ partialV S.domainEps S.radiusEps p ∧
      0 < partialV S.domainEps S.radiusEps p := by
  have hsB := S.solution
  have hdB' := hdB
  rw [hdomB] at hsB hdB'
  have hB : ∀ p ∈ S.domain, 1/2 ≤ partialV S.domain S.radius p := by
    rw [hdomB]
    exact rr63B_backgroundOutgoingLower hK hL hsB hdB'
  intro p hp
  have hpR : p ∈ regionIEps uIn a c L eps := hdomE ▸ hp
  let e := min p.2 a
  have hpe : p.1 ≤ e := le_min hpR.2.2.1 hpR.2.1
  have hseg : ∀ s ∈ Icc p.1 e, (s,p.2) ∈ S.domainEps := by
    intro s hss
    rw [hdomE]
    apply RrChainB.rr63Dc2I2_triangleInRegion hc ha hpR
    exact ⟨hss.1,hss.2.trans (min_le_right _ _),
      hss.2.trans (min_le_left _ _),le_rfl⟩
  have he : 1/2 ≤ partialV S.domainEps S.radiusEps (e,p.2) := by
    by_cases hle : p.2 ≤ a
    · have heq : e = p.2 := min_eq_left hle
      rw [(hdE.2 (e,p.2) (hseg e ⟨hpe,le_rfl⟩) heq).1]
    · have heq : e = a := min_eq_right (not_le.mp hle).le
      have hepR : (e,p.2) ∈ regionIEps uIn a c L eps := by
        rw [← hdomE]
        exact hseg e ⟨hpe,le_rfl⟩
      have hvB : p.2 ≤ b := by
        rw [heq] at hepR
        simpa only [hb] using hepR.2.2.2
      have hv : p.2 ∈ Icc a b := ⟨(not_le.mp hle).le,hvB⟩
      rw [heq,S.dRadius_eq hv]
      exact hB (a,p.2) (S.cone p.2 hv)
  have H := he.trans (RrChainB.rrF1D_outgoingTransport S.solutionEps hL hpe hseg
    (fun s hss => (hdE.1 _ (hseg s hss)).1))
  exact ⟨H,lt_of_lt_of_le (by norm_num) H⟩

end CriticalCollapse.Prio7
