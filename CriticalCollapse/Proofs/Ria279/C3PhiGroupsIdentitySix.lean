module

public import CriticalCollapse.Proofs.Ria279.C3PhiCalculusSix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull Cont180 Rij276

/-- Graph node RIB-C3PHI, P-G2 second group (RI-GAPS-B L261):
the six terms in the actual second derivative of f sqrt(r) Omega².
Only local C2 regularity within the original D is used. -/
theorem ribC3phi_G2_identity6 {D : Set (ℝ × ℝ)} {f S O : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hf : ContDiffWithinAt ℝ 2 f D p) (hS : ContDiffWithinAt ℝ 2 S D p)
    (hO : ContDiffWithinAt ℝ 2 O D p) :
    partialV D (partialV D (fun q => f q*S q*O q)) p =
      partialV D (partialV D f) p*S p*O p+
      2*partialV D f p*partialV D S p*O p+
      2*partialV D f p*S p*partialV D O p+
      f p*partialV D (partialV D S) p*O p+
      2*f p*partialV D S p*partialV D O p+
      f p*S p*partialV D (partialV D O) p := by
  have e1 := ribC3phi_secondProduct_local6 hD hp (hf.mul hS) hO
  have e2 := ribC3phi_secondProduct_local6 hD hp hf hS
  have e3 := partialV_mul (hD p hp) (hf.differentiableWithinAt (by norm_num))
    (hS.differentiableWithinAt (by norm_num))
  rw [e1,e2,e3]
  ring

/-- Graph node RIB-C3PHI, P-G2 third group (RI-GAPS-B L262):
the actual second derivative of -f H/4. -/
theorem ribC3phi_G3_identity6 {D : Set (ℝ × ℝ)} {f H : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hf : ContDiffWithinAt ℝ 2 f D p) (hH : ContDiffWithinAt ℝ 2 H D p) :
    partialV D (partialV D (fun q => -(f q*H q)/4)) p =
      -(partialV D (partialV D f) p*H p+
        2*partialV D f p*partialV D H p+f p*partialV D (partialV D H) p)/4 := by
  have he : (fun q => -(f q*H q)/4) = (fun q => (-(1:ℝ)/4)*(f q*H q)) := by
    funext q
    ring
  rw [he,ribC3phi_secondConst_local6 (-(1:ℝ)/4) hD hp (hf.mul hH),
    ribC3phi_secondProduct_local6 hD hp hf hH]
  ring

end CriticalCollapse.Ria279
