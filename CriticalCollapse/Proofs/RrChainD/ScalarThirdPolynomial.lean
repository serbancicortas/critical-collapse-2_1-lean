module

public import CriticalCollapse.Proofs.RrChainD.ScalarSecondWeights

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): multiplication
of two time/width monomials, including the zero outgoing edge. -/
theorem strip2_powerMonomial_mul {U W : ℝ} (hU : 0 < U) (hW : 0 ≤ W)
    (b p d s : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (W^b*U^p)*(W^d*U^s) = W^(b+d)*U^(p+s) := by
  rw [mul_mul_mul_comm,← Real.rpow_add hU,
    ← Real.rpow_add_of_nonneg hW hb hd]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): exact expansion
of the seven reduced third-scalar source weights into sixteen monomials.
The equality retains both zero-width and mixed-scale terms. -/
theorem strip2G_scalarThirdPolynomial {U W a m q : ℝ}
    (hU : 0 < U) (hW : 0 ≤ W) (hm : 4 ≤ m) (hq : q ≤ m/2) :
    let D := U^(a+2)+W^(2*m-1)
    let R2 := U^(2*a+3)+U^(a+2)*W^(m-1-q)+W^(2*m-2)
    let R3 := U^(3*a+4)+U^(a+2)*W^(m-2-q)+W^(2*m-3)
    let P1 := U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2)
    let P2 := U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2)
    R3*U^(-(3 : ℝ)/2)+R2*P1*U^(-(3 : ℝ)/2)+D*U^(a-(1 : ℝ)/2)*P1+
      D*P2*U^(-(3 : ℝ)/2)+D*R2*U^(-(5 : ℝ)/2)+D^2*P1*U^(-(5 : ℝ)/2)+D^3*U^(-(7 : ℝ)/2) =
      7*U^(3*a+(5 : ℝ)/2)+W^(m-q-2)*U^(a+(1 : ℝ)/2)+W^(2*m-3)*U^(-(3 : ℝ)/2)+
      3*W^(m-1)*U^(2*a+1)+2*W^(m-q-1)*U^(2*a+(3 : ℝ)/2)+W^(2*m-q-2)*U^a+
      2*W^(2*m-2)*U^(a-(1 : ℝ)/2)+2*W^(3*m-3)*U^(-2 : ℝ)+
      8*W^(2*m-1)*U^(2*a+(1 : ℝ)/2)+3*W^(3*m-2)*U^(a-1)+W^(m-2)*U^a+
      W^(3*m-q-2)*U^(a-(1 : ℝ)/2)+W^(4*m-3)*U^(-(5 : ℝ)/2)+
      4*W^(4*m-2)*U^(a-(3 : ℝ)/2)+W^(5*m-3)*U^(-3 : ℝ)+W^(6*m-3)*U^(-(7 : ℝ)/2) := by
  have hw1 : 0 ≤ m-1 := by linarith
  have hw2 : 0 ≤ m-2 := by linarith
  have hw3 : 0 ≤ 2*m-1 := by linarith
  have hw4 : 0 ≤ 2*m-2 := by linarith
  have hw5 : 0 ≤ 2*m-3 := by linarith
  have hw6 : 0 ≤ m-1-q := by linarith
  have hw7 : 0 ≤ m-2-q := by linarith
  let D := W^(0 : ℝ)*U^(a+2)+W^(2*m-1)*U^(0 : ℝ)
  let R2 := W^(0 : ℝ)*U^(2*a+3)+W^(m-1-q)*U^(a+2)+W^(2*m-2)*U^(0 : ℝ)
  let R3 := W^(0 : ℝ)*U^(3*a+4)+W^(m-2-q)*U^(a+2)+W^(2*m-3)*U^(0 : ℝ)
  let P1 := W^(0 : ℝ)*U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2)
  let P2 := W^(0 : ℝ)*U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2)
  have E :
      R3*(W^(0 : ℝ)*U^(-(3 : ℝ)/2))+R2*P1*(W^(0 : ℝ)*U^(-(3 : ℝ)/2))+
      D*(W^(0 : ℝ)*U^(a-(1 : ℝ)/2))*P1+D*P2*(W^(0 : ℝ)*U^(-(3 : ℝ)/2))+
      D*R2*(W^(0 : ℝ)*U^(-(5 : ℝ)/2))+(D*D)*P1*(W^(0 : ℝ)*U^(-(5 : ℝ)/2))+
      ((D*D)*D)*(W^(0 : ℝ)*U^(-(7 : ℝ)/2)) =
      7*U^(3*a+(5 : ℝ)/2)+W^(m-q-2)*U^(a+(1 : ℝ)/2)+W^(2*m-3)*U^(-(3 : ℝ)/2)+
      3*W^(m-1)*U^(2*a+1)+2*W^(m-q-1)*U^(2*a+(3 : ℝ)/2)+W^(2*m-q-2)*U^a+
      2*W^(2*m-2)*U^(a-(1 : ℝ)/2)+2*W^(3*m-3)*U^(-2 : ℝ)+
      8*W^(2*m-1)*U^(2*a+(1 : ℝ)/2)+3*W^(3*m-2)*U^(a-1)+W^(m-2)*U^a+
      W^(3*m-q-2)*U^(a-(1 : ℝ)/2)+W^(4*m-3)*U^(-(5 : ℝ)/2)+
      4*W^(4*m-2)*U^(a-(3 : ℝ)/2)+W^(5*m-3)*U^(-3 : ℝ)+W^(6*m-3)*U^(-(7 : ℝ)/2) := by
    dsimp only [D,R2,R3,P1,P2]
    simp only [add_mul,mul_add]
    simp (disch := positivity) only [strip2_powerMonomial_mul hU hW]
    ring_nf
    simp only [Real.rpow_zero,one_mul]
  dsimp only
  convert E using 1
  simp only [D,R2,R3,P1,P2,Real.rpow_zero,mul_one,one_mul]
  ring

end CriticalCollapse.RrChainD
