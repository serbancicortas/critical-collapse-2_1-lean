module

public import CriticalCollapse.Proofs.Ria279.E6Root

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull Rij276

/-- Graph node C2PHI-MAIN (C2PHI-I L67–106): the four source
clauses may use one enlarged coefficient, with their displayed order
and all within-domain derivative expressions preserved. -/
theorem c2phiMain_combine {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ} {d CF CW CN Q : ℝ}
    (hFQ : CF ≤ Q) (hWQ : CW ≤ Q) (hAQ : 2*CN ≤ Q) (hBQ : 3*CN ≤ Q)
    (hr : ∀ p ∈ D, 0 ≤ r p)
    (hF : ∀ p ∈ D, |partialV D F p| ≤ CF*r p*|p.1|^d*|p.2|^(-d-1))
    (hW : ∀ p ∈ D, |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
      CW*Real.sqrt (r p)*|p.1|^d*|p.2|^(-d-1))
    (hA : ∀ p ∈ D, |partialV D (partialV D f) p| ≤ 2*CN*r p*|p.1|^d*|p.2|^(-d-1))
    (hB : ∀ p ∈ D, |partialU D (partialV D (partialV D f)) p| ≤ 3*CN*|p.1|^d*|p.2|^(-d-1)) :
    ∀ p ∈ D,
      |partialV D F p| ≤ Q*r p*|p.1|^d*|p.2|^(-d-1) ∧
      |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        Q*Real.sqrt (r p)*|p.1|^d*|p.2|^(-d-1) ∧
      |partialV D (partialV D f) p| ≤ Q*r p*|p.1|^d*|p.2|^(-d-1) ∧
      |partialU D (partialV D (partialV D f)) p| ≤ Q*|p.1|^d*|p.2|^(-d-1) := by
  intro p hp
  have hR := hr p hp
  refine ⟨?_,?_,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_right hFQ (show 0 ≤ r p*|p.1|^d*|p.2|^(-d-1) by positivity)
    nlinarith only [hF p hp,hm]
  · have hm := mul_le_mul_of_nonneg_right hWQ (show 0 ≤ Real.sqrt (r p)*|p.1|^d*|p.2|^(-d-1) by positivity)
    nlinarith only [hW p hp,hm]
  · have hm := mul_le_mul_of_nonneg_right hAQ (show 0 ≤ r p*|p.1|^d*|p.2|^(-d-1) by positivity)
    nlinarith only [hA p hp,hm]
  · have hm := mul_le_mul_of_nonneg_right hBQ (show 0 ≤ |p.1|^d*|p.2|^(-d-1) by positivity)
    nlinarith only [hB p hp,hm]

end CriticalCollapse.Ria279
