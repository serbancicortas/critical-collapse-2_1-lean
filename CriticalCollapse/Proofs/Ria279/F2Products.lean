module

public import CriticalCollapse.Proofs.Ria279.C2ForcingDerivative
public import CriticalCollapse.Proofs.Ria279.LapseSecondFormula

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node RIB-F2, equation (2.4.1) (RI-GAPS-B L220–225):
the exact second outgoing product rule in the source within-domain
convention, on any domain where both factors are C2. -/
theorem ribF2_secondProduct {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q*g q)) p =
      partialV D (partialV D f) p*g p+2*partialV D f p*partialV D g p+
        f p*partialV D (partialV D g) p := by
  have df := hf.differentiableOn (by norm_num) p hp
  have dg := hg.differentiableOn (by norm_num) p hp
  have dfv := differentiableWithinAt_partialV hf hD hp
  have dgv := differentiableWithinAt_partialV hg hD hp
  have he : EqOn (partialV D (fun q => f q*g q))
      (fun q => partialV D f q*g q+f q*partialV D g q) D := by
    intro q hq
    exact partialV_mul (hD q hq) (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  have hadd := partialV_add (hD p hp) (dfv.mul dg) (df.mul dgv)
  have hm1 := partialV_mul (hD p hp) dfv dg
  have hm2 := partialV_mul (hD p hp) df dgv
  simp only [Pi.mul_def] at hadd hm1 hm2
  rw [partialV_congr he hp,hadd,hm1,hm2]
  ring

/-- Graph node RIB-F2, equation (2.4.1) (RI-GAPS-B L220–225):
the six exact terms of the twice differentiated forcing on a C2
coefficient domain; this is an intermediate identity for the off-centre route. -/
theorem ribF2_secondForcing_of_inputs {D : Set (ℝ × ℝ)} {F P Q gU gV : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hP : ContDiffOn ℝ 2 P D) (hQ : ContDiffOn ℝ 2 Q D)
    (hU : ContDiffOn ℝ 2 gU D) (hV : ContDiffOn ℝ 2 gV D)
    (he : EqOn F (fun q => Q q*gU q-P q*gV q) D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D F) p =
      -partialV D (partialV D P) p*gV p-2*partialV D P p*partialV D gV p-
      P p*partialV D (partialV D gV) p+partialV D (partialV D Q) p*gU p+
      2*partialV D Q p*partialV D gU p+Q p*partialV D (partialV D gU) p := by
  have heV : EqOn (partialV D F) (partialV D (fun q => Q q*gU q-P q*gV q)) D :=
    fun q hq => partialV_congr he hq
  have hsub := ribLapse2_second_sub hD (hQ.mul hU) (hP.mul hV) hp
  rw [partialV_congr heV hp,hsub,ribF2_secondProduct hD hQ hU hp,ribF2_secondProduct hD hP hV hp]
  ring

end CriticalCollapse.Ria279
