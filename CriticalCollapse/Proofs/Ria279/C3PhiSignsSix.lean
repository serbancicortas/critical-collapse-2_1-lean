module

public import CriticalCollapse.Proofs.Ria279.C3PhiPointwiseSix

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, uniform coefficients (RI-GAPS-B L276–303):
all coefficients used in the P-G2 source assembly are nonnegative;
they depend only on |Lambda| and C0. -/
theorem ribC3phi_coefficientSigns6 (Λ C : ℝ) (hC : 0 ≤ C) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C
    let J := (|Λ|/2)*(C*(1+L)+3*C/4)
    let CF := (2*C+(|Λ|/2)*C)+(2*C+4*J)+4*C
    let CN := CF+3*T+((|Λ|/2)*C)*T+(4*J)*T
    let CA := 2*CN
    let CL := C*(1+L)
    let Q19 := T*(1+T)+T+T*(1+CA)+CA+(|Λ|/2)*CL
    let Q20 := 1+|Λ|/2+4*Q19
    let CQl := 4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2
    let CSa := C*(1+T)^2+T+T^2/2
    let CSb := C*(1+T)*(1+CA)+2*T*(1+CA)+2*CA
    let C3R := CSa+2*CSb+CQl
    let C3B := 1+|C3R|
    let QΩ := C*(Q20+(1+L)^2)
    let CU := (|Λ|/2)*C
    let AA := T+CA
    0 ≤ T ∧ 0 ≤ L ∧ 0 ≤ J ∧ 0 ≤ CF ∧ 0 ≤ CN ∧ 0 ≤ CA ∧
      0 ≤ CU ∧ 0 ≤ 4*J ∧ 0 ≤ C3B ∧ 0 ≤ CL ∧ 0 ≤ QΩ ∧ 0 ≤ AA := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B QΩ CU AA
  have hCG : 0 ≤ CG := by dsimp only [CG]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hCF : 0 ≤ CF := by dsimp only [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp only [CN]; positivity
  have hCA : 0 ≤ CA := by dsimp only [CA]; positivity
  have hCU : 0 ≤ CU := by dsimp only [CU]; positivity
  have h4J : 0 ≤ 4*J := by positivity
  have hC3B : 0 ≤ C3B := add_nonneg zero_le_one (abs_nonneg C3R)
  have hCL : 0 ≤ CL := mul_nonneg hC (add_nonneg zero_le_one hL)
  have hQ19 : 0 ≤ Q19 := add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg hT (add_nonneg zero_le_one hT)) hT)
    (mul_nonneg hT (add_nonneg zero_le_one hCA))) hCA)
    (mul_nonneg (div_nonneg (abs_nonneg Λ) (by norm_num)) hCL)
  have hQ20 : 0 ≤ Q20 := add_nonneg (add_nonneg zero_le_one
    (div_nonneg (abs_nonneg Λ) (by norm_num))) (mul_nonneg (by norm_num) hQ19)
  have hQΩ : 0 ≤ QΩ := mul_nonneg hC (add_nonneg hQ20 (sq_nonneg (1+L)))
  have hAA : 0 ≤ AA := add_nonneg hT hCA
  exact ⟨hT,hL,hJ,hCF,hCN,hCA,hCU,h4J,hC3B,hCL,hQΩ,hAA⟩

end CriticalCollapse.Ria279
