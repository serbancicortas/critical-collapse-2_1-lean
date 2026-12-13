module

public import CriticalCollapse.Proofs.GarfR.Energy

@[expose] public section

namespace CriticalCollapse.GarfR2

open Set GarfExact DoubleNull GarfR

/-- Graph node RIA-EI (RI-GAPS-A L160-L186, arXiv v1 L.1149-1150), root
export. `D ⊆ D_0` carries a solution of (wave equation phi) with within-`D`
derivatives (`UniqueDiffOn D`, `φ ∈ C²`, `r ∈ C¹`) and centre gauge `r = 0` on
the diagonal. At every `p ∈ D` with `r p > 0` and `p ∈ closure (interior D)`, with
`a := ∂_u φ̃`, `b := ∂_v φ̃` (tilde = difference from the Garfinkle triple of the
same `c`), `q̃ := ∂_u r + 1/2`, `p̃ := ∂_v r - 1/2`:
`∂_v(a²) - ∂_u(b²) + (a-b)²/(2r) = I + II`, together with the four-term bounds
(error I in I) and (error II in I). The Garfinkle-triple parameters, `Λ`-window
and `u_in` context play no role; (wave equation r) is not used. -/
theorem riaEi_root {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hsub : D ⊆ D0) (c : ℝ)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hz : ∀ t : ℝ, (t,t) ∈ D → r (t,t) = 0)
    (hw : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p =
      -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) (hrp : 0 < r p) :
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
        energyErrorI (r p) (a p) (b p) qT pT + energyErrorII (a p) (b p) lU lV gU gV) ∧
    |energyErrorI (r p) (a p) (b p) qT pT| ≤
      (1/r p)*|pT*a p*b p| + (1/r p)*|qT*(b p)^2| + (1/r p)*|qT*a p*b p| +
        (1/r p)*|pT*(a p)^2| ∧
    |energyErrorII (a p) (b p) lU lV gU gV| ≤
      |gU*lV*b p| + |gV*lU*b p| + |gU*lV*a p| + |gV*lU*a p| := by
  have hφG : ContDiffOn ℝ 2 (phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num)).mono hsub
  have hf : ContDiffOn ℝ 2 (fun q => φ q - phi c q) D := hφ.sub hφG
  have hc := partialU_partialV_comm hf hD hp hpi
  have he := riaEi_sourceForm_withCommutator hD hsub c hr hφ hz hw hp hrp
  dsimp only at he ⊢
  refine ⟨?_, riaEi_errorI_bound _ _ _ _ _ hrp, riaEi_errorII_bound _ _ _ _ _ _⟩
  simpa only [← hc, sub_self, mul_zero, add_zero] using he

end CriticalCollapse.GarfR2
