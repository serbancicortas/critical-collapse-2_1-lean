module

public import CriticalCollapse.Proofs.Ria279.Errors

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact GarfR LocRi191

/-- R63B-3-SRC-CLIPPED, source L1091,L1099–1105: the actual energy
error II is dominated by the three literal absolute interaction densities. -/
theorem r63b3srcClipped_errorIISplit7 (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ)
    (c : ℝ) (p : ℝ × ℝ) :
    |riaErrorII D r f c p| ≤ incomingII D r f c p+
      outgoingII1 D r f c p+outgoingII2 D r f c p := by
  let a := partialU D f p
  let b := partialV D f p
  let x := partialU D (fun q => Real.log (r q)) p-partialU D (fun q => Real.log (radius q)) p
  let y := partialV D (fun q => Real.log (r q)) p-partialV D (fun q => Real.log (radius q)) p
  let g := partialU D (phi c) p
  let h := partialV D (phi c) p
  have hh := riaEi_errorII_bound a b x y g h
  change |energyErrorII a b x y g h| ≤ |a| * (|g*y|+|h*x|)+|b*g*y|+|b*h*x|
  simp only [abs_mul] at hh ⊢
  nlinarith only [hh]

end CriticalCollapse.Ria279
