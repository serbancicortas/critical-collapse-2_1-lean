module

public import CriticalCollapse.Proofs.RrChainA.ClippedFifthStep
public import CriticalCollapse.Proofs.RrChainA.ClippedFifthClosure

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact Ria279 Ri211 Rij276

/-- The K4a energy estimate on a domain closed under clipped pasts.
All quantitative constants come from the radius, forcing and cone bounds. -/
theorem r63b4_clippedFifthEnergyOnRegion {G : Set (ℝ × ℝ)} {Λ c C B seam : ℝ}
    (hc : 1/2 ≤ c^2) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ) (hD0 : G ⊆ D0)
    (hseam : ∀ p ∈ G, p.1 ≤ seam)
    (hpast : ∀ p ∈ G, clippedDelta7 p.1 p.2 seam ⊆ G)
    (hgap : ∀ p ∈ G, (p.2-p.1)/4 ≤ r p)
    (hsmall : ∀ p ∈ G, C*(r p)^2*(|p.1|/|p.2|)^(c^2) ≤ 1/64)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hF : ∀ p ∈ G, |scalarForcing G r c p| ≤
      4*C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))) :
    let f := fun q => φ q-phi c q
    (∀ t, (t,t) ∈ G →
      partialU G f (t,t) = 0 ∧ partialV G f (t,t) = 0 ∧
      partialV G (partialU G f) (t,t) = 0 ∧ partialV G (partialV G f) (t,t) = 0) →
    (∀ p ∈ G, (∫ t in min p.2 seam..p.2, (partialV G f (min p.2 seam,t))^2) ≤
      B*improvedWeight (c^2) r p) →
    ∀ p ∈ G, clippedEnergy7 G f p.1 p.2 seam ≤
      2*(B+128*C^2)*improvedWeight (c^2) r p := by
  intro f hjet hflux p hpg
  have hf : ContDiffOn ℝ 3 f G := hsol.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  have hrS (q : ℝ × ℝ) (h : q ∈ G) : 0 ≤ partialV G r q ∧ partialU G r q ≤ 0 := by
    have hp' := (hp q h).trans (hsmall q h)
    have hq' := (hq q h).trans (hsmall q h)
    exact ⟨by linarith only [(abs_le.mp hp').1],by linarith only [(abs_le.mp hq').2]⟩
  refine r63b4_closeClippedFifthEnergy (hD0 hpg).1 (hseam p hpg) (hD0 hpg).2
    hc (show 0 ≤ B+128*C^2 by positivity) hsol.2.1 hf (hpast p hpg)
    (fun t ht => hjet t (hpast p hpg ⟨ht.1,le_min le_rfl (ht.2.trans (min_le_right _ _)),
      ht.2.trans (min_le_left _ _)⟩))
    (fun q hq => hgap q (hpast p hpg hq)) ?_
  intro M hM hE q hqT hql
  have hqG := hpast p hpg hqT
  have hqS := hseam q hqG
  have hW : 0 ≤ improvedWeight (c^2) r q := by
    have hr := (hdata.1 q hqG).1
    unfold improvedWeight
    positivity
  rcases hqS.lt_or_eq with hlt | heq
  · have hsub : clippedDelta7 q.1 q.2 seam ⊆ clippedDelta7 p.1 p.2 seam :=
      fun z hz => ⟨hqT.1.trans hz.1,hz.2.1,hz.2.2.trans hqT.2.2⟩
    have hg : q.2-q.1 ≤ 4*r q := by linarith only [hgap q hqG]
    have h := r63b4_clippedFifthEnergyStep hql hlt (hD0 hqG).2 hc hC hM
      (LocRi191.gtContU_solution_two hsol) hdata hD0 (hpast q hqG) hg (hsmall q hqG)
      (fun z hz => hrS z (hpast q hqG hz)) (fun z hz => hp z (hpast q hqG hz))
      (fun z hz => hq z (hpast q hqG hz)) (fun z hz => hF z (hpast q hqG hz))
      (fun z hz => hE z (hsub hz))
    have hb := hflux q hqG
    change clippedEnergy7 G f q.1 q.2 seam ≤
      (∫ t in min q.2 seam..q.2, (partialV G f (min q.2 seam,t))^2) +
        (128*C^2+M/2)*improvedWeight (c^2) r q at h
    linarith only [h,hb]
  · have hm : min q.2 seam = seam := min_eq_right (heq ▸ hql.le)
    have hb := hflux q hqG
    rw [hm,← heq] at hb
    rw [clippedEnergy7,hm,← heq,intervalIntegral.integral_same,add_zero]
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg C,hM]) hW)

end CriticalCollapse.RrChainA
