module

public import CriticalCollapse.Proofs.GarfR2.Energy

@[expose] public section

namespace CriticalCollapse.Ready141

open Set GarfExact DoubleNull GarfR

/-- Graph node P:main-proposition-region-i#energy-identity-I (paper
L.1084-L.1092). This is the Region-I pointwise energy identity
and its two error bounds, using the source-ordered convention
`a = d_u (phi - phi_Gar)`, `b = d_v (phi - phi_Gar)`. -/
theorem energyIdentityI {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hsub : D ⊆ D0) (c : ℝ)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hz : ∀ t : ℝ, (t,t) ∈ D → r (t,t) = 0)
    (hw : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p =
      -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hrp : 0 < r p) :
    let f := fun q => φ q - phi c q
    let a := partialU D f
    let b := partialV D f
    let qT := partialU D r p + 1/2
    let pT := partialV D r p - 1/2
    let lU := partialU D (fun q => Real.log (r q)) p -
      partialU D (fun q => Real.log (radius q)) p
    let lV := partialV D (fun q => Real.log (r q)) p -
      partialV D (fun q => Real.log (radius q)) p
    let gU := partialU D (phi c) p
    let gV := partialV D (phi c) p
    (partialV D (fun q => (a q)^2) p - partialU D (fun q => (b q)^2) p +
      (a p - b p)^2/(2*r p) =
        energyErrorI (r p) (a p) (b p) qT pT +
          energyErrorII (a p) (b p) lU lV gU gV) ∧
    |energyErrorI (r p) (a p) (b p) qT pT| ≤
      (1/r p)*|pT*a p*b p| + (1/r p)*|qT*(b p)^2| +
        (1/r p)*|qT*a p*b p| + (1/r p)*|pT*(a p)^2| ∧
    |energyErrorII (a p) (b p) lU lV gU gV| ≤
      |gU*lV*b p| + |gV*lU*b p| + |gU*lV*a p| + |gV*lU*a p| := by
  exact GarfR2.riaEi_root hD hsub c hr hφ hz hw hp hpi hrp

end CriticalCollapse.Ready141
