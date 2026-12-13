module

public import CriticalCollapse.Proofs.RrChainE.FirstStripMatchingPartials

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData RiiEps

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2–2.3).
The Region I radius difference and its incoming partial give the matching
data in the common first-strip chart, with the same cubic and quadratic
incoming powers as in (I-e). -/
theorem rr64c1_regionIRadiusTraces {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ {Cr Cδ : ℝ}, 0 ≤ Cr → 0 ≤ Cδ →
    ∀ {uIn eps : ℝ}, uIn ∈ Ico (-U) 0 →
      0 < eps → eps ≤ 1/16 → eps < eps1 uIn →
      let c := b0c n
      let v := vCurveEps c Λ eps
      let I := regionIEps uIn (uEps eps) c Λ eps
      let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        v p.1 ≤ p.2 ∧ p.2 ≤ v (uEps eps)}
      let D := firstStripSourceDomain n Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
      let t := fun x => b0Vchart n (v x)
      ∀ {r rE : ℝ × ℝ → ℝ},
        DifferentiableOn ℝ r (I ∪ T) → DifferentiableOn ℝ rE (I ∪ T) →
        (∀ p ∈ I, |r p| ≤ Cr*|p.1| ∧
          |RiEps.radiusDifference r rE p| ≤ Cδ*eps*(r p)^2*|p.1| ∧
          |partialU I (RiEps.radiusDifference r rE) p| ≤ Cδ*eps*r p*|p.1|) →
        ∀ x ∈ Icc uIn (sourceConeCutoff eps),
          |(rE ∘ F) (x,t x)-(r ∘ F) (x,t x)| ≤
            (Cδ*Cr^2)*eps*|x|^3 ∧
          |partialU D (rE ∘ F) (x,t x)-partialU D (r ∘ F) (x,t x)| ≤
            (Cδ*Cr)*eps*|x|^2 := by
  obtain ⟨U,hU,H⟩ := rr64c1_matchingDifferences hn hΛ
  refine ⟨U,hU,?_⟩
  intro Cr Cδ hCr hCδ uIn eps hu he he₁ heRange c v I T D F t r rE hr hrE hRegionI x hx
  have hZero : DifferentiableOn ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) (I ∪ T) := by
    fun_prop
  have hx' : x ∈ Icc uIn (uEps eps) := hx
  obtain ⟨hp,_,hValue,hSlope,_,_,_⟩ := H hu he he₁ heRange hr hrE hZero hZero x hx'
  obtain ⟨hRadius,hΔ,hΔu⟩ := hRegionI (x,v x) hp
  change (rE ∘ F) (x,t x)-(r ∘ F) (x,t x) = _ at hValue
  change partialU D (rE ∘ F) (x,t x)-partialU D (r ∘ F) (x,t x) = _ at hSlope
  rw [hValue,hSlope]
  have hRadiusSq : (r (x,v x))^2 ≤ (Cr*|x|)^2 := by
    rw [← sq_abs (r (x,v x))]
    exact pow_le_pow_left₀ (abs_nonneg _) hRadius 2
  have hRadius' : r (x,v x) ≤ Cr*|x| := (le_abs_self _).trans hRadius
  constructor
  · calc
      _ ≤ Cδ*eps*(r (x,v x))^2*|x| := hΔ
      _ ≤ Cδ*eps*(Cr*|x|)^2*|x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRadiusSq (by positivity))
          (abs_nonneg _)
      _ = _ := by ring
  · calc
      _ ≤ Cδ*eps*r (x,v x)*|x| := hΔu
      _ ≤ Cδ*eps*(Cr*|x|)*|x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRadius' (by positivity))
          (abs_nonneg _)
      _ = _ := by ring

end CriticalCollapse.RrChainE
