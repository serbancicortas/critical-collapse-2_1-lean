module

public import CriticalCollapse.Proofs.Ria279.C3PhiCentreAlgebraSix
public import CriticalCollapse.Proofs.Ria279.C3PhiWeightedCentreFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt LocRi191 Rij276

/-- Graph node RIB-C3PHI, boundary term in 2.5.1 (RI-GAPS-B
L309–313): cubic scalar cancellation and a bounded third scalar jet
make the weighted third derivative O(sqrt(r)). This is the precise
minimal-C3 boundary majorant used before taking the centre limit. -/
theorem ribC3phi_weightedThird_cubic_bound6 {S A B f f1 f2 f3 rv rvv rvvv w3 : ℝ}
    (hS : 0 < S) (hA : 0 ≤ A) (hB : 0 ≤ B) (hSB : S^2 ≤ B)
    (hf : |f| ≤ A*S^6) (hf1 : |f1| ≤ A*S^4)
    (hf2 : |f2| ≤ A*S^2) (hf3 : |f3| ≤ A)
    (hrv : |rv| ≤ B) (hrvv : |rvv| ≤ B) (hrvvv : |rvvv| ≤ B)
    (he : w3 = S*f3+(3*rv/(2*S))*f2+
      3*(rvv/(2*S)-rv^2/(4*S^3))*f1+
      f*(rvvv/(2*S)-3*rv*rvv/(4*S^3)+3*rv^3/(8*S^5))) :
    |w3| ≤ (A*(1+2*B+3*B^2+3*B^3))*S := by
  have hS0 : S ≠ 0 := hS.ne'
  have hAp : 0 ≤ A/S^2 := by positivity
  have b0 : |f| ≤ (A/S^2)*S^8 := hf.trans_eq (by field_simp)
  have b1 : |f1| ≤ (A/S^2)*S^6 := hf1.trans_eq (by field_simp)
  have b2 : |f2| ≤ (A/S^2)*S^4 := hf2.trans_eq (by field_simp)
  have b3 : |f3| ≤ (A/S^2)*S^2 := hf3.trans_eq (by field_simp)
  have hh := ribC3phi_weightedThird_bound6 hS hAp hB hSB b0 b1 b2 b3 hrv hrvv hrvvv he
  convert hh using 1
  field_simp

end CriticalCollapse.Ria279
