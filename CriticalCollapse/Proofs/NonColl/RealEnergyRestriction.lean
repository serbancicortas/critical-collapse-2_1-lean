module

public import CriticalCollapse.Proofs.NonColl.RealTriangle
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Rii283 RiiX2

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1657): the
nested real source triangles control outgoing flux on one fixed carrier.
Within-domain derivatives are identified on each nondegenerate smaller
triangle; a collapsed interval has zero flux. -/
theorem l94Audit_realFixedFlux {c Λ uIn u v δ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) :
    let m := 1 / (2 * (1 - c ^ 2))
    let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let hi : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let S := fun t => (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn t v
    ∀ ψ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ (S u) →
    (∀ t ∈ Icc u (hi V),
      (∫ W in lo t..V, partialV (S t) ψ (t,W) ^ 2) +
        (∫ s in t..hi V, ∫ W in lo s..V, |s|⁻¹ * partialV (S t) ψ (s,W) ^ 2) ≤ |t| ^ δ) →
    ∀ t ∈ Icc u (hi V), (∫ W in lo t..V, partialV (S u) ψ (t,W) ^ 2) ≤ |t| ^ δ := by
  intro m lo V hi S ψ hψ hEnergy t ht
  have hm : 0 < m := (l94Audit_sourceParameters hc hc1).2.1
  have hback : inverseVChart m V = v := (l94Audit_chartInverse hm).2.2.1 v hp.2.2.2
  obtain ⟨hu,hV,hneg,hvert,hhor,_⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have htmem : (t,V) ∈ S u := (hhor V ⟨hV,le_rfl⟩).2.2 t ht
  have htR : (t,v) ∈ regionII c Λ uIn := by
    obtain ⟨z,hz,hzEq⟩ := htmem
    have hfst : z.1 = t := congrArg Prod.fst hzEq
    have hsnd : l94VChart m z.2 = V := congrArg Prod.snd hzEq
    have heq : inverseVChart m (l94VChart m z.2) = z.2 :=
      (l94Audit_chartInverse hm).2.2.1 z.2 hz.1.2.2.2
    rw [hsnd,hback] at heq
    have hzPair : z = (t,v) := Prod.ext hfst heq.symm
    rw [hzPair] at hz
    exact hz.1
  have htlo : lo t ≤ V := (hvert t ht).2.1
  rcases lt_or_eq_of_le htlo with hnd | hdeg
  · obtain ⟨htu,htV,_,htvert,_,hUnique⟩ := l94Audit_realTriangle hc hc1 hΛ htR
    have hQ : UniqueDiffOn ℝ (S t) := hUnique hnd
    have hsub : S t ⊆ S u := by
      rintro q ⟨z,hz,rfl⟩
      exact ⟨z,⟨hz.1,ht.1.trans hz.2.1,hz.2.2⟩,rfl⟩
    have heq (q : ℝ × ℝ) (hq : q ∈ S t) :
        partialV (S t) ψ q = partialV (S u) ψ q :=
      Model2.partialV_subset hsub hQ hq (hψ.differentiableOn (by norm_num) q (hsub hq))
    have hbulk : 0 ≤ ∫ s in t..hi V, ∫ W in lo s..V, |s|⁻¹ * partialV (S t) ψ (s,W) ^ 2 := by
      apply intervalIntegral.integral_nonneg ht.2
      intro s hs
      apply intervalIntegral.integral_nonneg (htvert s hs).2.1
      intro W hW
      positivity
    have hflux : (∫ W in lo t..V, partialV (S u) ψ (t,W) ^ 2) =
        ∫ W in lo t..V, partialV (S t) ψ (t,W) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro W hW
      rw [uIcc_of_le hnd.le] at hW
      have hmem : (t,W) ∈ S t := (htvert t ⟨le_rfl,ht.2⟩).2.2 W hW
      exact congrArg (fun x : ℝ => x ^ 2) (heq _ hmem).symm
    rw [hflux]
    linarith [hEnergy t ht]
  · rw [hdeg,intervalIntegral.integral_same]
    positivity

end CriticalCollapse.NonColl
