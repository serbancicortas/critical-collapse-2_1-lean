module

public import CriticalCollapse.Proofs.RrChainB.DeltaTriangle
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM §2.4; wave equation r):
the actual outgoing radius derivative increases when integrating backwards
along an incoming segment for nonpositive Lambda and nonnegative radius. -/
theorem rrF1D_outgoingTransport {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {Λ u b v : ℝ} (hs : IsDoubleNullSolution 3 Λ D O r phi) (hΛ : Λ ≤ 0)
    (hub : u ≤ b) (hseg : ∀ s ∈ Icc u b, (s,v) ∈ D)
    (hr : ∀ s ∈ Icc u b, 0 ≤ r (s,v)) :
    partialV D r (b,v) ≤ partialV D r (u,v) := by
  have hv : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hs.2.2.2.1.of_le (by norm_num)) hs.2.1
  have hi := Energy2.integral_partialU_segment hs.2.1 hv
    (a := u) (b := b) (V := v) (by simpa only [uIcc_of_le hub] using hseg)
  have hn : (∫ s in u..b, partialU D (partialV D r) (s,v)) ≤ 0 := by
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hub
    intro s hss
    have H := (hs.2.2.2.2.2.2 (s,v) (hseg s hss)).2.1
    have hm : Λ*O (s,v)*r (s,v) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hΛ (hs.2.2.2.2.2.1 _ (hseg s hss)).le) (hr s hss)
    linarith only [H,hm]
  rw [hi] at hn
  linarith only [hn]

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM §2.4): on the actual epsilon
region, outgoing radius positivity follows from the complete prescribed
solution/data carrier and centre data. The endpoint of every incoming
segment is either the centre or C_eps, including the source corner. -/
theorem rrF1D_epsilonOutgoing {c Λ eps uIn a b : ℝ} (hΛ : Λ ≤ 0)
    (hc : cEps c eps ≠ 0) (ha : a < 0)
    (S : NonCollapsingSolutionData a b eps Λ)
    (hdom : S.domainEps = regionIEps uIn a c Λ eps)
    (hb : b = vCurveEps c Λ eps a)
    {g : ℝ → ℝ} (hd : HasCenterData S.domainEps g S.OmegaEpsSq S.radiusEps S.phiEps) :
    ∀ p ∈ S.domainEps, 0 < partialV S.domainEps S.radiusEps p := by
  intro p hp
  have hpR : p ∈ regionIEps uIn a c Λ eps := hdom ▸ hp
  let e := min p.2 a
  have hpe : p.1 ≤ e := le_min hpR.2.2.1 hpR.2.1
  have hseg : ∀ s ∈ Icc p.1 e, (s,p.2) ∈ S.domainEps := by
    intro s hs
    rw [hdom]
    apply rr63Dc2I2_triangleInRegion hc ha hpR
    exact ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),le_rfl⟩
  have he : 0 < partialV S.domainEps S.radiusEps (e,p.2) := by
    by_cases hle : p.2 ≤ a
    · have heq : e = p.2 := min_eq_left hle
      have H := (hd.2 (e,p.2) (hseg e ⟨hpe,le_rfl⟩) heq).1
      rw [H]
      norm_num
    · have heq : e = a := min_eq_right (not_le.mp hle).le
      have hvB : p.2 ≤ b := by
        have H : (a,p.2) ∈ regionIEps uIn a c Λ eps := by
          rw [← hdom]
          simpa only [heq] using hseg e ⟨hpe,le_rfl⟩
        simpa only [hb] using H.2.2.2
      have hx : p.2 ∈ Icc a b := ⟨(not_le.mp hle).le,hvB⟩
      rw [heq,S.dRadius_eq hx]
      exact S.dRadius_pos p.2 hx
  have H := rrF1D_outgoingTransport S.solutionEps hΛ hpe hseg
    (fun s hs => (hd.1 (s,p.2) (hseg s hs)).1)
  exact he.trans_le H

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM §2.4): the source background
outgoing derivative is positive throughout its original Region I. The
proof uses the radius equation and centre data, without a numerical
background estimate premise. -/
theorem rrF1D_backgroundOutgoing {c K Λ uIn : ℝ} (hK : 0 < K) (hΛ : Λ ≤ 0)
    {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ri211.regionK (c^2) K uIn) O r phi)
    {g : ℝ → ℝ} (hd : HasCenterData (Ri211.regionK (c^2) K uIn) g O r phi) :
    ∀ p ∈ Ri211.regionK (c^2) K uIn,
      0 < partialV (Ri211.regionK (c^2) K uIn) r p := by
  intro p hp
  have htri := Ri211.riaEs_region_triangle (sq_nonneg c) hK hp
  have hs2 : IsDoubleNullSolution 2 Λ (Ri211.regionK (c^2) K uIn) O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),
      hs.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hseg : ∀ s ∈ Icc p.1 p.2, (s,p.2) ∈ Ri211.regionK (c^2) K uIn :=
    fun s hs => htri ⟨hs.1,hs.2,le_rfl⟩
  have H := LocRi191.improveA3_partialV_lower hs2 hΛ hp.2.2.1 hseg
    (fun s hs => (hd.1 (s,p.2) (hseg s hs)).1)
    (hd.2 (p.2,p.2) (hseg p.2 ⟨hp.2.2.1,le_rfl⟩) rfl).1
  linarith only [H]

end CriticalCollapse.RrChainB
