module

public import CriticalCollapse.Proofs.Rii283.XiData
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set

/-- RR-64-B1 (RR64B-CLOSE §3.3). The full data on the reference
matching curve give the five rows used by the lapse and radius
transports on a finite interval, with the same constant and the
within-domain derivatives of the common development. -/
theorem rr64b1_closedCurveRows_of_ambient {c Λ uIn t A : ℝ}
    (ht : t < 0) {RI D P : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hRI : UniqueDiffOn ℝ RI) (hD : UniqueDiffOn ℝ D)
    (hRIP : RI ⊆ P) (hDP : D ⊆ P)
    (hr : DifferentiableOn ℝ r P) (hφ : DifferentiableOn ℝ φ P)
    (hData : HasCurveCData c Λ uIn RI A Ω r φ)
    (hCurve : ∀ u ∈ Icc uIn t, (u,vCurve c Λ u) ∈ RI ∩ D) :
    ∀ u ∈ Icc uIn t, let v := vCurve c Λ u
      |(Model2.renormDvPhi D r φ (u,v))^2 * partialV D r (u,v) -
        (c^2 / |v|)| ≤ A*(|u|^(2-alphaC c)*|v|^(-1:ℝ)) ∧
      |r (u,v)-(v-u)/2| ≤ A*|u|^(3:ℕ) ∧
      |Real.log (Model2.renormLapse D Ω r (u,v)) -
        (Real.log 2 - 2 * c^2 * Real.log (4 * Real.sqrt (v/u)))| ≤ A*|u|^(2-alphaC c) ∧
      |partialV D r (u,v)-1/2| ≤ A*|u|^(2-alphaC c) ∧
      |partialU D r (u,v)+1/2| ≤ A*|u|^(2:ℕ) := by
  intro u hu v
  let p := (u,v)
  obtain ⟨hpRI,hpD⟩ := hCurve u hu
  have hpC : p ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hu.1,hu.2.trans_lt ht⟩,rfl⟩
  have hrP := hr p (hDP hpD)
  have hφP := hφ p (hDP hpD)
  have hrU : partialU D r p = partialU RI r p := (Model2.partialU_subset hDP hD hpD hrP).trans
    (Model2.partialU_subset hRIP hRI hpRI hrP).symm
  have hrV : partialV D r p = partialV RI r p := (Model2.partialV_subset hDP hD hpD hrP).trans
    (Model2.partialV_subset hRIP hRI hpRI hrP).symm
  have hφV : partialV D φ p = partialV RI φ p := (Model2.partialV_subset hDP hD hpD hφP).trans
    (Model2.partialV_subset hRIP hRI hpRI hφP).symm
  change |(Model2.renormDvPhi D r φ p)^2 * partialV D r p -
      (c^2 / |p.2|)| ≤ A*(|p.1|^(2-alphaC c)*|p.2|^(-1:ℝ)) ∧
    |r p-(p.2-p.1)/2| ≤ A*|p.1|^(3:ℕ) ∧
    |Real.log (Model2.renormLapse D Ω r p) -
      (Real.log 2 - 2*c^2*Real.log (4*Real.sqrt (p.2/p.1)))| ≤ A*|p.1|^(2-alphaC c) ∧
    |partialV D r p-1/2| ≤ A*|p.1|^(2-alphaC c) ∧
    |partialU D r p+1/2| ≤ A*|p.1|^(2:ℕ)
  simp only [Model2.renormDvPhi,Model2.renormLapse,hrU,hrV,hφV]
  have h := hData p hpC
  exact ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.2,h.2.2.2.2.2.2.1,h.2.2.2.2.2.1⟩

end CriticalCollapse.RrChainD
