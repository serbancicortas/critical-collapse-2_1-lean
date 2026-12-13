module

public import CriticalCollapse.Proofs.RrChainD.PowerIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainD
open MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): every monomial
of the complete third-scalar source polynomial is integrable on a closed
negative-time interval. No source estimate is used for integrability. -/
theorem strip2G_scalarThirdPolynomialIntegrable {u v W a m : ℝ}
    (huv : u ≤ v) (hv : v < 0) :
    IntervalIntegrable (fun s =>
7*|s|^(3*a+(5 : ℝ)/2)+
      W^(m-(m/(a+2))-2)*|s|^(a+(1 : ℝ)/2)+
      W^(2*m-3)*|s|^(-(3 : ℝ)/2)+
      3*W^(m-1)*|s|^(2*a+1)+
      2*W^(m-(m/(a+2))-1)*|s|^(2*a+(3 : ℝ)/2)+
      W^(2*m-(m/(a+2))-2)*|s|^(a)+
      2*W^(2*m-2)*|s|^(a-(1 : ℝ)/2)+
      2*W^(3*m-3)*|s|^(-2 : ℝ)+
      8*W^(2*m-1)*|s|^(2*a+(1 : ℝ)/2)+
      3*W^(3*m-2)*|s|^(a-1)+
      W^(m-2)*|s|^(a)+
      W^(3*m-(m/(a+2))-2)*|s|^(a-(1 : ℝ)/2)+
      W^(4*m-3)*|s|^(-(5 : ℝ)/2)+
      4*W^(4*m-2)*|s|^(a-(3 : ℝ)/2)+
      W^(5*m-3)*|s|^(-3 : ℝ)+
      W^(6*m-3)*|s|^(-(7 : ℝ)/2)) volume u v := by
  have i1 := (strip2_powerIntegrable huv hv (3*a+(5 : ℝ)/2)).const_mul 7
  have i2 := (strip2_powerIntegrable huv hv (a+(1 : ℝ)/2)).const_mul (W^(m-(m/(a+2))-2))
  have i3 := (strip2_powerIntegrable huv hv (-(3 : ℝ)/2)).const_mul (W^(2*m-3))
  have i4 := (strip2_powerIntegrable huv hv (2*a+1)).const_mul (3*W^(m-1))
  have i5 := (strip2_powerIntegrable huv hv (2*a+(3 : ℝ)/2)).const_mul (2*W^(m-(m/(a+2))-1))
  have i6 := (strip2_powerIntegrable huv hv (a)).const_mul (W^(2*m-(m/(a+2))-2))
  have i7 := (strip2_powerIntegrable huv hv (a-(1 : ℝ)/2)).const_mul (2*W^(2*m-2))
  have i8 := (strip2_powerIntegrable huv hv (-2 : ℝ)).const_mul (2*W^(3*m-3))
  have i9 := (strip2_powerIntegrable huv hv (2*a+(1 : ℝ)/2)).const_mul (8*W^(2*m-1))
  have i10 := (strip2_powerIntegrable huv hv (a-1)).const_mul (3*W^(3*m-2))
  have i11 := (strip2_powerIntegrable huv hv (a)).const_mul (W^(m-2))
  have i12 := (strip2_powerIntegrable huv hv (a-(1 : ℝ)/2)).const_mul (W^(3*m-(m/(a+2))-2))
  have i13 := (strip2_powerIntegrable huv hv (-(5 : ℝ)/2)).const_mul (W^(4*m-3))
  have i14 := (strip2_powerIntegrable huv hv (a-(3 : ℝ)/2)).const_mul (4*W^(4*m-2))
  have i15 := (strip2_powerIntegrable huv hv (-3 : ℝ)).const_mul (W^(5*m-3))
  have i16 := (strip2_powerIntegrable huv hv (-(7 : ℝ)/2)).const_mul (W^(6*m-3))
  exact (((((((((((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9).add i10).add i11).add i12).add i13).add i14).add i15).add i16)

end CriticalCollapse.RrChainD
