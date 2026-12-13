module

public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem

/-- Source main-2026-12-04.tex L.862, L.893-L.899: a double-null field
expressed in the Bondi chart on the actual image of the radius map.
The inverse is used only on that image in the source statements. -/
noncomputable def sourceBondiField (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ := f (Function.invFunOn (Gt36.bondiMap r) D q)

/-- Source main-2026-12-04.tex L.893-L.899: the k-th radial derivative
within the actual fixed-u Bondi image, evaluated at the source point.
This is the source jet, not an independently prescribed coefficient. -/
noncomputable def sourceRadialJet (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ)
    (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDerivWithin k (fun ρ => sourceBondiField D r f (p.1, ρ))
    (BondiConv2.fixedUSlice (Gt36.bondiMap r '' D) p.1) (r p)

end CriticalCollapse.Rrx294
