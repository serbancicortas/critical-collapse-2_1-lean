module

public import CriticalCollapse.Proofs.BondiConv2.Null
public import CriticalCollapse.Proofs.BondiConv2.Radial
public import CriticalCollapse.Proofs.BondiConv2.Difference

@[expose] public section

namespace CriticalCollapse.BondiConv2

open Set

/-- Fixed-u source interval of a coordinate domain, arXiv v1 L.921 and L.893–903.
Applied to the Bondi image, this is the actual radial domain at that u. -/
def fixedUSlice (D : Set (ℝ × ℝ)) (u : ℝ) : Set ℝ := {v | (u, v) ∈ D}

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.955), typing bridge:
the within-source-slice derivative is the frozen within-spacetime partialV. -/
theorem derivWithin_fixedUSlice_eq_partialV {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hI : UniqueDiffWithinAt ℝ (fixedUSlice D p.1) p.2)
    (hf : DifferentiableWithinAt ℝ f D p) :
    derivWithin (fun v => f (p.1, v)) (fixedUSlice D p.1) p.2 = partialV D f p := by
  have hpath : HasDerivWithinAt (fun v : ℝ => ((p.1, v) : ℝ × ℝ))
      (0, 1) (fixedUSlice D p.1) p.2 := by
    simpa using ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
  have hc := hf.hasFDerivWithinAt.comp_hasDerivWithinAt p.2 hpath
    (fun _ hv => hv)
  simpa [Function.comp_def, partialV] using hc.derivWithin hI

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.952–958), full export.
All four identities hold at each chart point of D. Radial derivatives use the
actual fixed-u source slice and the fixed-u slice of its Bondi image. The only
non-typing condition is nonvanishing frozen partialV of r; C3 means ContDiffOn
on the two coordinate domains. The independently defined n and the gammabar
relation are exported in Null.lean. -/
theorem bondiConversionFormulas {D : Set (ℝ × ℝ)} {F r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hI : UniqueDiffOn ℝ (fixedUSlice D p.1))
    (hJ : UniqueDiffOn ℝ (fixedUSlice (Gt36.bondiMap r '' D) p.1))
    (hF : ContDiffOn ℝ 3 F (Gt36.bondiMap r '' D)) (hr : ContDiffOn ℝ 3 r D)
    (hv : partialV D r p ≠ 0) :
    let B := Gt36.bondiMap r '' D
    let I := fixedUSlice D p.1
    let J := fixedUSlice B p.1
    let f := fun ρ => F (p.1, ρ)
    let R := fun v => r (p.1, v)
    let g := fun v => F (p.1, r (p.1, v))
    bondiN B (Gt36.bondiGammabar D r p) F (Gt36.bondiMap r p) =
        partialU D (fun q => F (Gt36.bondiMap r q)) p ∧
    derivWithin f J (r p) = derivWithin g I p.2 / partialV D r p ∧
    iteratedDerivWithin 2 f J (r p) =
      iteratedDerivWithin 2 g I p.2 / partialV D r p ^ 2 -
        iteratedDerivWithin 2 R I p.2 * derivWithin g I p.2 / partialV D r p ^ 3 ∧
    iteratedDerivWithin 3 f J (r p) =
      iteratedDerivWithin 3 g I p.2 / partialV D r p ^ 3 -
      3 * iteratedDerivWithin 2 R I p.2 * iteratedDerivWithin 2 g I p.2 /
        partialV D r p ^ 4 -
      iteratedDerivWithin 3 R I p.2 * derivWithin g I p.2 / partialV D r p ^ 4 +
      3 * iteratedDerivWithin 2 R I p.2 ^ 2 * derivWithin g I p.2 /
        partialV D r p ^ 5 := by
  have hrp := (hr p hp).differentiableWithinAt (by norm_num)
  have hpB : Gt36.bondiMap r p ∈ Gt36.bondiMap r '' D := mem_image_of_mem _ hp
  have hFp := (hF _ hpB).differentiableWithinAt (by norm_num)
  refine ⟨bondiNConversion hD hp hrp hFp, ?_⟩
  have hpI : p.2 ∈ fixedUSlice D p.1 := by simpa [fixedUSlice] using hp
  have hpath : ContDiff ℝ 3 (fun v : ℝ => ((p.1, v) : ℝ × ℝ)) :=
    contDiff_const.prodMk contDiff_id
  have hrI : ContDiffOn ℝ 3 (fun v => r (p.1, v)) (fixedUSlice D p.1) :=
    hr.comp hpath.contDiffOn (fun _ hx => hx)
  have hFJ : ContDiffOn ℝ 3 (fun ρ => F (p.1, ρ))
      (fixedUSlice (Gt36.bondiMap r '' D) p.1) :=
    hF.comp hpath.contDiffOn (fun _ hx => hx)
  have hmap : MapsTo (fun v => r (p.1, v)) (fixedUSlice D p.1)
      (fixedUSlice (Gt36.bondiMap r '' D) p.1) := by
    intro v hv
    exact ⟨(p.1, v), hv, rfl⟩
  have he := derivWithin_fixedUSlice_eq_partialV (hI p.2 hpI) hrp
  have hvI : derivWithin (fun v => r (p.1, v)) (fixedUSlice D p.1) p.2 ≠ 0 := by
    rwa [he]
  have h := bondiRadialConversions F r p.1 p.2 _ _ hI hJ hpI hmap hFJ hrI hvI
  simpa only [Prod.mk.eta, he] using h

/-- Graph node P:bondi-difference-formula (arXiv v1 L.959–962), actual-domain
export. The two radial domains are fixed-u slices of the two Bondi images.
The epsilon slice is a closed interval; equality is domain typing only,
and its nondegeneracy is not assumed. C3 is on the epsilon radial domain. -/
theorem bondiDifferenceFormulaOnIcc (D Dε : Set (ℝ × ℝ))
    (F Fε r rε : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c d : ℝ)
    (hJε : fixedUSlice (Gt36.bondiMap rε '' Dε) p.1 = Icc c d)
    (hFε : ContDiffOn ℝ 3 (fun ρ => Fε (p.1, ρ))
      (fixedUSlice (Gt36.bondiMap rε '' Dε) p.1))
    (hsegment : uIcc (rε p) (r p) ⊆
      fixedUSlice (Gt36.bondiMap r '' D) p.1 ∩
        fixedUSlice (Gt36.bondiMap rε '' Dε) p.1)
    (i : ℕ) (hi : i ≤ 2) :
    let J := fixedUSlice (Gt36.bondiMap r '' D) p.1
    let Jε := fixedUSlice (Gt36.bondiMap rε '' Dε) p.1
    iteratedDerivWithin i (fun ρ => Fε (p.1, ρ)) Jε (r p) -
        iteratedDerivWithin i (fun ρ => F (p.1, ρ)) J (r p) =
      (iteratedDerivWithin i (fun ρ => Fε (p.1, ρ)) Jε (rε p) -
        iteratedDerivWithin i (fun ρ => F (p.1, ρ)) J (r p)) +
      ∫ ρ in rε p..r p, iteratedDerivWithin (i + 1) (fun ρ => Fε (p.1, ρ)) Jε ρ := by
  have hreg := hFε
  rw [hJε] at hreg hsegment
  have h := bondiDifferenceFormulaIcc F Fε r rε p.1 p.2
    (fixedUSlice (Gt36.bondiMap r '' D) p.1) c d hreg
    (by simpa only [Prod.mk.eta] using hsegment) i hi
  simpa only [Prod.mk.eta, ← hJε] using h

/-- Graph node P:bondi-difference-formula (arXiv v1 L.959–962), actual-domain
export for any source radial intervals with unique derivatives. All endpoint
and integrand derivatives are taken within the corresponding Bondi image
slice, and the actual integration segment lies in both radial domains. -/
theorem bondiDifferenceFormulaOn (D Dε : Set (ℝ × ℝ))
    (F Fε r rε : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hJε : UniqueDiffOn ℝ (fixedUSlice (Gt36.bondiMap rε '' Dε) p.1))
    (hFε : ContDiffOn ℝ 3 (fun ρ => Fε (p.1, ρ))
      (fixedUSlice (Gt36.bondiMap rε '' Dε) p.1))
    (hsegment : uIcc (rε p) (r p) ⊆
      fixedUSlice (Gt36.bondiMap r '' D) p.1 ∩
        fixedUSlice (Gt36.bondiMap rε '' Dε) p.1)
    (i : ℕ) (hi : i ≤ 2) :
    let J := fixedUSlice (Gt36.bondiMap r '' D) p.1
    let Jε := fixedUSlice (Gt36.bondiMap rε '' Dε) p.1
    iteratedDerivWithin i (fun ρ => Fε (p.1, ρ)) Jε (r p) -
        iteratedDerivWithin i (fun ρ => F (p.1, ρ)) J (r p) =
      (iteratedDerivWithin i (fun ρ => Fε (p.1, ρ)) Jε (rε p) -
        iteratedDerivWithin i (fun ρ => F (p.1, ρ)) J (r p)) +
      ∫ ρ in rε p..r p, iteratedDerivWithin (i + 1) (fun ρ => Fε (p.1, ρ)) Jε ρ := by
  have h := bondiDifferenceFormula F Fε r rε p.1 p.2 _ _ hJε hFε
    (by simpa only [Prod.mk.eta] using hsegment) i hi
  simpa only [Prod.mk.eta] using h

end CriticalCollapse.BondiConv2
