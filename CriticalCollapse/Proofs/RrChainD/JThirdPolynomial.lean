module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdPolynomial

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-CLOSE section 5.2, L3-integ: the full third-lapse
transport majorant, after eliminating both mixed scalar jets, expands
into sixteen time/width monomials. The pure lower-endpoint half-power
term is retained and the zero-width edge is included. -/
theorem strip2J_thirdLapsePolynomial {U W a m q : ℝ}
    (hU : 0 < U) (hW : 0 ≤ W) (hm : 4 ≤ m) (hq : q ≤ m/2) :
    let D := U^(a+2)+W^(2*m-1)
    let R2 := U^(2*a+3)+U^(a+2)*W^(m-1-q)+W^(2*m-2)
    let P1 := U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2)
    let P2 := U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2)
    let P3 := U^(3*a+3)+W^(m-3)*U^(-(1 : ℝ)/2)+W^(m-2-q)*U^(a+1)
    let L1 := U^(a+1)+W^(m-1-q)
    let L2 := U^(2*a+2)+W^(m-2-q)
    (U^a*P1+U^(-1 : ℝ)*P2+R2*U^(-2 : ℝ)+D*U^(-2 : ℝ)*P1+D^2*U^(-3 : ℝ))*P1+
      (U^(-1 : ℝ)*P1+D*U^(-2 : ℝ))*P2+U^(-1 : ℝ)*P3+U^a*(L2+L1^2) =
      10*U^(3*a+2) +
      W^(m-3)*U^(-(3 : ℝ)/2) +
      2*W^(m-q-2)*U^(a) +
      W^(2*m-2*q-2)*U^(a) +
      3*W^(2*m-2)*U^(a-1) +
      W^(4*m-2)*U^(a-2) +
      W^(4*m-3)*U^(-3 : ℝ) +
      8*W^(m-1)*U^(2*a+(1 : ℝ)/2) +
      W^(5*m-3)*U^(-(7 : ℝ)/2) +
      3*W^(m-2)*U^(a-(1 : ℝ)/2) +
      2*W^(3*m-3)*U^(-(5 : ℝ)/2) +
      4*W^(2*m-1)*U^(2*a) +
      2*W^(2*m-3)*U^(-2 : ℝ) +
      3*W^(m-q-1)*U^(2*a+1) +
      W^(2*m-q-2)*U^(a-(1 : ℝ)/2) +
      4*W^(3*m-2)*U^(a-(3 : ℝ)/2) := by
  have hw1 : 0 ≤ m-1 := by linarith
  have hw2 : 0 ≤ m-2 := by linarith
  have hw3 : 0 ≤ m-3 := by linarith
  have hw4 : 0 ≤ 2*m-1 := by linarith
  have hw5 : 0 ≤ 2*m-2 := by linarith
  have hw6 : 0 ≤ m-1-q := by linarith
  have hw7 : 0 ≤ m-2-q := by linarith
  let D := W^(0 : ℝ)*U^(a+2)+W^(2*m-1)*U^(0 : ℝ)
  let R2 := W^(0 : ℝ)*U^(2*a+3)+W^(m-1-q)*U^(a+2)+W^(2*m-2)*U^(0 : ℝ)
  let P1 := W^(0 : ℝ)*U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2)
  let P2 := W^(0 : ℝ)*U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2)
  let P3 := W^(0 : ℝ)*U^(3*a+3)+W^(m-3)*U^(-(1 : ℝ)/2)+W^(m-2-q)*U^(a+1)
  let L1 := W^(0 : ℝ)*U^(a+1)+W^(m-1-q)*U^(0 : ℝ)
  let L2 := W^(0 : ℝ)*U^(2*a+2)+W^(m-2-q)*U^(0 : ℝ)
  let O := W^(0 : ℝ)*U^a
  let I1 := W^(0 : ℝ)*U^(-1 : ℝ)
  let I2 := W^(0 : ℝ)*U^(-2 : ℝ)
  let I3 := W^(0 : ℝ)*U^(-3 : ℝ)
  have E : (O*P1+I1*P2+R2*I2+D*I2*P1+(D*D)*I3)*P1+
      (I1*P1+D*I2)*P2+I1*P3+O*(L2+L1*L1) =
      10*U^(3*a+2) +
      W^(m-3)*U^(-(3 : ℝ)/2) +
      2*W^(m-q-2)*U^(a) +
      W^(2*m-2*q-2)*U^(a) +
      3*W^(2*m-2)*U^(a-1) +
      W^(4*m-2)*U^(a-2) +
      W^(4*m-3)*U^(-3 : ℝ) +
      8*W^(m-1)*U^(2*a+(1 : ℝ)/2) +
      W^(5*m-3)*U^(-(7 : ℝ)/2) +
      3*W^(m-2)*U^(a-(1 : ℝ)/2) +
      2*W^(3*m-3)*U^(-(5 : ℝ)/2) +
      4*W^(2*m-1)*U^(2*a) +
      2*W^(2*m-3)*U^(-2 : ℝ) +
      3*W^(m-q-1)*U^(2*a+1) +
      W^(2*m-q-2)*U^(a-(1 : ℝ)/2) +
      4*W^(3*m-2)*U^(a-(3 : ℝ)/2) := by
    dsimp only [D,R2,P1,P2,P3,L1,L2,O,I1,I2,I3]
    simp only [add_mul,mul_add]
    simp (disch := positivity) only [strip2_powerMonomial_mul hU hW]
    ring_nf
    simp only [Real.rpow_zero,one_mul]
  dsimp only
  convert E using 1
  simp only [D,R2,P1,P2,P3,L1,L2,O,I1,I2,I3,Real.rpow_zero,mul_one,one_mul]
  ring

end CriticalCollapse.RrChainD
