module

public import CriticalCollapse.Proofs.P51x289.Geometry

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- The analytic background datum of Proposition 5.1, main-2026-12-04.tex
L1837–1843; the past collar is the precise H0 reading in
STATEMENTS-S5-S6 L122–130. The thirteen fields are hypotheses on C0-minus,
not a definition of the theorem's conclusion. All derivatives stay within
the background domain; the highest mixed derivatives use the source's
u-slice reading (P51-E3-ROWS L11–23, Corr-6). -/
structure ExteriorBackground (k n : ℕ) (Λ κ C_H uIn : ℝ) where
  domain : Set (ℝ × ℝ)
  lapse : ℝ × ℝ → ℝ
  radius : ℝ × ℝ → ℝ
  scalar : ℝ × ℝ → ℝ
  past : domain ⊆ {p | p.2 ≤ 0}
  cone : ∀ u ∈ Ico uIn 0, (u,0) ∈ domain
  collar : ∀ u₁ ∈ Ico uIn 0, ∃ δ : ℝ, 0 < δ ∧ Icc uIn u₁ ×ˢ Icc (-δ) 0 ⊆ domain
  solution : IsDoubleNullSolution k Λ domain lapse radius scalar
  h1 : ∀ u ∈ Ico uIn 0,
    C_H⁻¹*|Real.log (-u)| ≤ |scalar (u,0)| ∧ |scalar (u,0)| ≤ C_H*|Real.log (-u)|
  h2 : ∀ u ∈ Ico uIn 0,
    C_H⁻¹*|u|⁻¹ ≤ |partialU domain scalar (u,0)| ∧ |partialU domain scalar (u,0)| ≤ C_H*|u|⁻¹
  h3 : ∀ u ∈ Ico uIn 0, ∀ j : ℕ, 1 ≤ j → j ≤ k →
    |((partialV domain)^[j] scalar) (u,0)| ≤ C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1))
  h4 : ∀ u ∈ Ico uIn 0, ∀ j : ℕ, 1 ≤ j → j ≤ k →
    |Cm232.mixedV (Ico uIn 0) domain j scalar (u,0)| ≤ C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1)
  h5 : ∀ u ∈ Ico uIn 0, |radius (u,0)+u/2| ≤ C_H*|u|^(Elem.b0c n^2+2)
  h6 : ∀ u ∈ Ico uIn 0, |partialU domain radius (u,0)+1/2| ≤ C_H*|u|^(Elem.b0c n^2+1)
  h7 : ∀ u ∈ Ico uIn 0,
    |partialV domain radius (u,0)-(κ/2)*|u|^(Elem.b0c n^2+2)| ≤
      C_H*((κ/2)*|u|^(Elem.b0c n^2+2))*|u|^(2-Elem.b0alpha n)
  h8 : ∀ u ∈ Ico uIn 0, ∀ i : ℕ, i ≤ k+1 →
    |((partialV domain)^[i] radius) (u,0)| ≤ C_H*|u|^((i:ℝ)*(Elem.b0c n^2+1)+1)
  h9 : ∀ u ∈ Ico uIn 0, ∀ i : ℕ, i ≤ k+1 →
    |Cm232.mixedV (Ico uIn 0) domain i radius (u,0)| ≤ C_H*|u|^((i:ℝ)*(Elem.b0c n^2+1))
  h10 : ∀ u ∈ Ico uIn 0,
    C_H⁻¹*|u|^(Elem.b0c n^2) ≤ lapse (u,0) ∧ lapse (u,0) ≤ C_H*|u|^(Elem.b0c n^2)
  h11 : ∀ u ∈ Ico uIn 0, |partialU domain lapse (u,0)| ≤ C_H*|u|^(Elem.b0c n^2-1)
  h12 : ∀ u ∈ Ico uIn 0, ∀ j : ℕ, 1 ≤ j → j ≤ k →
    |((partialV domain)^[j] (fun p => Real.log (lapse p))) (u,0)| ≤
      C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1))
  h13 : ∀ u ∈ Ico uIn 0, ∀ j : ℕ, 1 ≤ j → j ≤ k →
    |Cm232.mixedV (Ico uIn 0) domain j (fun p => Real.log (lapse p)) (u,0)| ≤
      C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1)
  scalar_top : ∀ u ∈ Ico uIn 0,
    HasDerivWithinAt (fun s => ((partialV domain)^[k] scalar) (s,0))
      (Cm232.mixedV (Ico uIn 0) domain k scalar (u,0)) (Ico uIn 0) u
  lapse_top : ∀ u ∈ Ico uIn 0,
    HasDerivWithinAt (fun s => ((partialV domain)^[k] (fun p => Real.log (lapse p))) (s,0))
      (Cm232.mixedV (Ico uIn 0) domain k (fun p => Real.log (lapse p)) (u,0)) (Ico uIn 0) u
  radius_top : ∀ u ∈ Ico uIn 0,
    HasDerivWithinAt (fun s => ((partialV domain)^[k+1] radius) (s,0))
      (Cm232.mixedV (Ico uIn 0) domain (k+1) radius (u,0)) (Ico uIn 0) u

end CriticalCollapse.P51x289
