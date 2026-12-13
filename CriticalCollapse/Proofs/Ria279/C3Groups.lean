module

public import CriticalCollapse.Proofs.Ria279.C3RadiusIdentity
public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section
namespace CriticalCollapse.Ria279
open DoubleNull GarfExact

/-- RI-GAPS-B L198–201, group (a) in (2.3.1): the first
scalar cancellation group in the differentiated Ray equation. -/
noncomputable def ribC3rScalarA (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  let A := partialV D (fun q => φ q-phi c q) p
  (partialV D r p-1/2)*(partialV D φ p)^2+(1/2)*A*(2*partialV D (phi c) p+A)

/-- RI-GAPS-B L200–202, group (b) in (2.3.1): the second
scalar cancellation group in the differentiated Ray equation. -/
noncomputable def ribC3rScalarB (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  (r p-radius p)*partialV D φ p*partialV D (partialV D φ) p+
  radius p*(partialV D (fun q => φ q-phi c q) p*partialV D (partialV D φ) p+
    partialV D (phi c) p*partialV D (partialV D (fun q => φ q-phi c q)) p)

/-- RI-GAPS-B L202–204, groups (c)+(d)+(e) in (2.3.1):
the lapse cancellation group in the differentiated Ray equation. -/
noncomputable def ribC3rLapse (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  let L := partialV D (fun q => Real.log (Ω q))
  let LG := partialV D (fun q => Real.log (lapse c q))
  partialV D (partialV D r) p*L p+(partialV D r p-1/2)*partialV D L p+
    (1/2)*(partialV D L p-partialV D LG p)

end CriticalCollapse.Ria279
