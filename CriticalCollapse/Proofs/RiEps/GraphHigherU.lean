module

public import CriticalCollapse.Proofs.RiEps.GraphRectangles

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.7, U7): the actual
epsilon-domain third-u scalar estimate needs no rectangle premise.
Closed rectangles, centre radius, finite-order commutation and the
five source products are supplied internally from primitive solution
and centre data and the lower numerical jet rows. -/
theorem scalarWave_thirdU_onEpsilonRegion (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {uIn uE c Lambda eps : ℝ}, uIn < uE →
      (∀ u ∈ Icc uIn uE, u < NCData.vCurveEps c Lambda eps u) →
      let D := NCData.regionIEps uIn uE c Lambda eps
      ∀ {O r phi : ℝ × ℝ → ℝ} {phiG : ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → HasCenterData D phiG O r phi →
      ∀ {u v seam U X : ℝ}, (u,v) ∈ D → u < v → seam ∈ Icc u v →
      0 < U → U ≤ 1 → 1 ≤ X →
      (∀ t ∈ Icc u v,
        1/4 ≤ partialV D r (u,t) ∧
        |partialU D r (u,t)| ≤ B ∧
        |partialU D (partialU D r) (u,t)| ≤ B*U ∧
        |partialU D (partialU D (partialU D r)) (u,t)| ≤ B*X ∧
        ∃ R A : ℝ, R*U ≤ B ∧ A*U^2 ≤ B*X ∧
          |partialU D (partialV D r) (u,t)| ≤ B*R ∧
          |partialU D (partialU D (partialV D r)) (u,t)| ≤ B*A ∧
          |partialU D phi (u,t)| ≤ B/U ∧
          |partialV D phi (u,t)| ≤ B/U*X^(1/2 : ℝ) ∧
          |partialU D (partialV D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ) ∧
          |partialU D (partialU D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ) ∧
          |partialU D (partialU D (partialV D phi)) (u,t)| ≤ B/U^3*X^(3/2 : ℝ)) →
      |partialU D (partialU D (partialU D phi)) (u,v)| ≤ C/U^3*X^(3/2 : ℝ) := by
  obtain ⟨C,hC,H⟩ := scalarWave_thirdU_weighted B hB
  refine ⟨C,hC,?_⟩
  intro uIn uE c Lambda eps hu hwidth D O r phi phiG hs hd
    u v seam U X hp huv hseam hU hU1 hX hrows
  have hclosure : D ⊆ closure (interior D) := epsilonRegion_subset_closure_interior hu hwidth
  have hsegment (t : ℝ) (ht : t ∈ Icc u v) : (u,t) ∈ D :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hr0 : r (u,u) = 0 := (hd.1 (u,u) (hsegment u ⟨le_rfl,huv.le⟩)).2.mpr rfl
  apply H hs.2.1 hclosure (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1
    (fun q hq => by have he := (hs.2.2.2.2.2.2 q hq).1; linarith only [he])
    huv hseam hU hU1 hX hsegment hr0
  · intro t ht _
    exact epsilonRegion_transport_rectangles hu hd hp t ht
  · exact hrows

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U8): on the actual
epsilon region, finite C3 suffices for the third-u lapse transport.
The rectangle coverage is proved; no fourth-order lapse/scalar
regularity or independent differentiability premise is required. -/
theorem lapse_thirdU_onEpsilonRegion (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {uIn uE c Lambda eps : ℝ}, uIn < uE →
      (∀ u ∈ Icc uIn uE, u < NCData.vCurveEps c Lambda eps u) →
      let D := NCData.regionIEps uIn uE c Lambda eps
      ∀ {O r phi : ℝ × ℝ → ℝ} {phiG : ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → HasCenterData D phiG O r phi →
      |Lambda/2| ≤ B → ∀ {u v : ℝ}, (u,v) ∈ D → v < 0 → -u ≤ 1 →
      let U := -u
      let L := fun q => Real.log (O q)
      |partialU D (partialU D (partialU D L)) (u,u)| ≤ B/U^3 →
      (∀ t ∈ Icc u v,
        let X := U/(-t)
        |partialU D phi (u,t)| ≤ B/U ∧
        |partialV D phi (u,t)| ≤ B/U*X^(1/2 : ℝ) ∧
        |partialU D (partialU D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ) ∧
        |partialU D (partialV D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ) ∧
        |partialU D (partialU D (partialU D phi)) (u,t)| ≤ B/U^3*X^(3/2 : ℝ) ∧
        |partialU D (partialU D (partialV D phi)) (u,t)| ≤ B/U^3*X^(3/2 : ℝ) ∧
        |partialU D (partialU D O) (u,t)| ≤ B/U^2*X^2) →
      |partialU D (partialU D (partialU D L)) (u,v)| ≤ C/U^3*(U/(-v)) := by
  obtain ⟨C,hC,H⟩ := lapse_thirdU_weighted B hB
  refine ⟨C,hC,?_⟩
  intro uIn uE c Lambda eps hu hwidth D O r phi phiG hs hd hl
    u v hp hv hU1 U L hcentre hrows
  have hclosure : D ⊆ closure (interior D) := epsilonRegion_subset_closure_interior hu hwidth
  have hsegment (t : ℝ) (ht : t ∈ Icc u v) : (u,t) ∈ D :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  apply H hs hclosure hl hp.2.2.1 hv hU1 hsegment
  · intro t ht
    obtain ⟨I,J,hI,hJ,hIn,huI,htJ,hsub,_⟩ := epsilonRegion_transport_rectangles hu hd hp t ht
    exact ⟨I,J,hI,hJ,hIn,huI,htJ,hsub⟩
  · exact hcentre
  · exact hrows

end CriticalCollapse.RiEps
