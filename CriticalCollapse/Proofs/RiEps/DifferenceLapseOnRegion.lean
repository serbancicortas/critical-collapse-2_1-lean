module

public import CriticalCollapse.Proofs.RiEps.CentreGeometry
public import CriticalCollapse.Proofs.RiEps.DifferenceLapseWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): the second-u
lapse difference on the actual epsilon region, with the centre input
and diagonal geometry proved from full frozen centre data. The lower
numerical source rows remain explicit component inputs. -/
theorem lapseDifference_secondU_onEpsilonRegion (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > 0, ∀ {uIn uE c Lambda eps theta : ℝ}, uIn < uE →
      (∀ u ∈ Icc uIn uE, u < NCData.vCurveEps c Lambda eps u) →
      let D := NCData.regionIEps uIn uE c Lambda eps
      ∀ {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi →
      IsDoubleNullSolution 3 Lambda D OE rE phiE →
      HasCenterData D (phiCenterLog c) O r phi →
      HasCenterData D (phiCenterLog ((1-eps)*c)) OE rE phiE →
      c^2 ≤ 1 → |Lambda/2| ≤ B →
      0 ≤ eps → eps ≤ 1 → 0 < theta → theta ≤ 1 →
      ∀ {u v : ℝ}, (u,v) ∈ D → v < 0 → -u ≤ 1 →
      let U := -u
      let L := fun q => Real.log (O q)
      let LE := fun q => Real.log (OE q)
      let DL := fun q => LE q-L q
      let dp := scalarDifference phi phiE eps
      (∀ t ∈ Icc u v,
        let X := U/(-t)
        |partialU D (partialU D dp) (u,t)| ≤ B*(eps/theta)/U^2*X^(1/2:ℝ)*X^theta ∧
        |partialU D dp (u,t)| ≤ B*eps ∧
        |partialV D phiE (u,t)| ≤ B/U*X^(1/2:ℝ) ∧
        |partialU D (partialV D phiE) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D phi) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
        |partialV D dp (u,t)| ≤ B*(eps/theta)/U*X^(1/2:ℝ)*X^theta ∧
        |partialU D phi (u,t)| ≤ B/U ∧
        |partialU D (partialV D dp) (u,t)| ≤ B*(eps/theta)/U^2*X^(1/2:ℝ)*X^theta ∧
        |partialV D phi (u,t)| ≤ B/U*X^(1/2:ℝ) ∧
        |partialU D (partialV D phi) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
        |partialU D LE (u,t)| ≤ B/U ∧ |partialU D DL (u,t)| ≤ B*eps/U ∧
        ∃ A : ℝ, A*U^2 ≤ B*X ∧
          |OE (u,t)-O (u,t)| ≤ B*(eps/theta)*A*X^theta ∧ |O (u,t)| ≤ B*A) →
      |partialU D (partialU D DL) (u,v)| ≤ C*eps*(theta⁻¹)^2/U^2*(U/(-v))^theta ∧
      |partialV D (partialU D (partialU D DL)) (u,v)| ≤
        C*eps*theta⁻¹/U^3*(U/(-v))^(1+theta) := by
  obtain ⟨C,hC,H⟩ := lapseDifference_secondU_weighted B (by linarith only [hB])
  refine ⟨C,hC,?_⟩
  intro uIn uE c Lambda eps theta hu hwidth D O r phi OE rE phiE hs he hd hde hc hl
    heps heps1 ht ht1 u v hp hv hU1 U L LE DL dp hrows
  have huv : u ≤ v := hp.2.2.1
  have hclosure : D ⊆ closure (interior D) := epsilonRegion_subset_closure_interior hu hwidth
  have hsegment (t : ℝ) (htm : t ∈ Icc u v) : (u,t) ∈ D :=
    ⟨hp.1,hp.2.1,htm.1,htm.2.trans hp.2.2.2⟩
  have huD : (u,u) ∈ D := hsegment u ⟨le_rfl,huv⟩
  have hdiag : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} u :=
    graphStrip_diagonal_uniqueDiff hu (fun s hsm => (hwidth s hsm).le) u huD
  have hcentre := (lapseDifference_secondU_centre hs he hd hde huD
    (huv.trans_lt hv) hdiag (hclosure huD) hc heps heps1).2
  have hcentreB : |partialU D (partialU D DL) (u,u)| ≤ B*eps/U^2 := by
    calc
      _ ≤ eps/(2*u^2) := hcentre
      _ = (1/2:ℝ)*eps/U^2 := by dsimp [U]; ring
      _ ≤ _ := by gcongr; linarith only [hB]
  exact H hs he hclosure hl heps heps1 ht ht1 huv hv hU1 hsegment hcentreB hrows

end CriticalCollapse.RiEps
