module

public import CriticalCollapse.Proofs.NonColl.PrescribedRegionISeam

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory B0 B0x287 Model2 DoubleNull GarfExact NCData Elem Geom
  Ri211 Riabc272 Rij276 Ria279 RiEps RrChainA Rrx294 MiscBGB GammaCe FrontierSeam
open scoped ContDiff

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §§2.1–2.3). On the prescribed
Region I solution, the positive-radius seam has matching normal and
mixed derivatives, with the triangular jump transport along the ray. -/
theorem seamC3RI_prescribed {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n:ℝ)^2) ∧
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c Λ eps
      ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ ∧
      HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ ∧
      (∀ v, (a,v) ∈ G →
        r (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      let left := G ∩ {p : ℝ × ℝ | p.2 ≤ a}
      let right := G ∩ {p : ℝ × ℝ | a ≤ p.2}
      let L := fun p => Real.log (Ω p)
      let ray := {u : ℝ | (u,a) ∈ G ∧ u < a}
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] φ) (u,a) = ((partialV right)^[k] φ) (u,a) ∧
        ((partialV left)^[k] L) (u,a) = ((partialV right)^[k] L) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] r) (u,a) = ((partialV right)^[k] r) (u,a)) ∧
      (∀ i j, i+j ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialU left)^[i] ((partialV left)^[j] r)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] r)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] φ)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] φ)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] L)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] L)) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u ∈ ray,
        HasDerivWithinAt (fun t => Real.sqrt (r (t,a)) *
          (((partialV right)^[k] φ) (t,a) - ((partialV left)^[k] φ) (t,a))) 0 ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[k] L) (t,a) -
          ((partialV left)^[k] L) (t,a)) 0 ray u) ∧
      (∀ u ∈ ray, ∃ dφ dL : ℝ,
        HasDerivWithinAt (fun t => ((partialV left)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV left)^[3] L) (t,a)) dL ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] L) (t,a)) dL ray u) ∧
      ContDiffOn ℝ 3 r G ∧ ContDiffOn ℝ 3 φ G ∧ ContDiffOn ℝ 3 L G ∧
      ContinuousOn ((partialV G)^[4] r) G :=
  seamC3RI_prescribed_of_inputs hn hΛ (r63b3_source hn hΛ) (r63b4_source hn hΛ)
    (rr63a_source hn hΛ (zero_lt_one : (0 : ℝ) < 1))

end CriticalCollapse.NonColl
