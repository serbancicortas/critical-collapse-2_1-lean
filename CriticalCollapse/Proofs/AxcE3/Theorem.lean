module

public import CriticalCollapse.Proofs.AxcEU2.Theorem

@[expose] public section

namespace CriticalCollapse.AxcE3

open AxcEU AxcEU2 AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.1 L.235,
§B.4(c)-(d) L.295-L.296,L.339-L.341; exact fix):
J1' is equivalent to existence in the full source C1 class with both
prescribed scalar edge values, at every admissible positive size.
The witness predicate imposes only the source C1 class; the construction
in AxcEU2.gtAxcExistence separately supplies a C2 radius. -/
theorem gtAxcExistence_c1_iff {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (D : ScalarData e ηe)
    (hη : 0 < η)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ)) :
    (∃ X : AxcGeo2.C1Class η Λ,
      HasIFEdges η e X.r X.ω X.φ ∧
      (∀ x ∈ Icc 0 η, X.φ (x, 0) = D.φ₁ x) ∧
      (∀ y ∈ Icc 0 η, X.φ (0, y) = D.φ₂ y)) ↔
      b * e.q₂ 0 = a * e.p₁ 0 := by
  constructor
  · rintro ⟨X, hXE, _, _⟩
    exact AxcEU2.gtAxcExistence_cornerNecessary he X
      (AxcEU2.le_etaL_iff.mp hsmall).1 hXE
  · intro hc
    obtain ⟨U, Q, _, _, _, _, _, _, _, _, _, hclass⟩ :=
      (AxcEU2.gtAxcExistence he hΛ D).2 η hη hsmall
    obtain ⟨X, _, _, hXE, hφ₁, hφ₂⟩ := hclass hc
    exact ⟨X, hXE, hφ₁, hφ₂⟩

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.283-L.296,
L.339-L.341; exact fix): the full C1-class existence iff
with the edge-domain cap separated from the analytic cutoff, whose
parameters after substituting Pi and G are exactly a,b,E0 and |Lambda|. -/
theorem gtAxcExistence_c1_iff_scoped {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (D : ScalarData e ηe)
    (hη : 0 < η) (hηe : η ≤ ηe)
    (hsmall : η ≤ analyticCutoff a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ)) :
    (∃ X : AxcGeo2.C1Class η Λ,
      HasIFEdges η e X.r X.ω X.φ ∧
      (∀ x ∈ Icc 0 η, X.φ (x, 0) = D.φ₁ x) ∧
      (∀ y ∈ Icc 0 η, X.φ (0, y) = D.φ₂ y)) ↔
      b * e.q₂ 0 = a * e.p₁ 0 :=
  gtAxcExistence_c1_iff he hΛ D hη (AxcEU2.le_etaL_iff.mpr ⟨hηe, hsmall⟩)

end CriticalCollapse.AxcE3
