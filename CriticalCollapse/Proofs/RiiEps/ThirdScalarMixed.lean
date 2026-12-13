module

public import CriticalCollapse.Proofs.RiiEps.ThirdScalarMixedWeights
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarThirdWave
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set DoubleNull

private theorem divide_wave_abs {U r x q : ℝ} (hU : 0 < U)
    (hr : U/4 ≤ r) (hx : |2*r*x| ≤ q) :
    |x| ≤ 2*q*U^(-(1:ℝ)) := by
  have hr0 : 0 < 2*r := by linarith
  rw [abs_mul,abs_of_pos hr0] at hx
  rw [Real.rpow_neg_one]
  have h := mul_le_mul_of_nonneg_right (show U/2 ≤ 2*r by linarith) (abs_nonneg x)
  apply (le_div_iff₀ hU).mpr
  linarith only [hx,h]

/-- Graph node STRIP2-G, G4 (STRIP2-CLOSE §§4.2, 4.5): the undivided
wave equation and its first outgoing commutation bound the two mixed
scalar jets used by the six-group kernel. -/
theorem third_scalar_mixed_from_solution {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {L U t a n K C : ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hn : 4 ≤ n) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hw : t^n ≤ K*U^((a+2)/2))
    (hr : U/4 ≤ r p) (hrhi : |r p| ≤ C*U) (hO : O p ≤ C*U^a)
    (hru : |partialU D r p| ≤ C)
    (hrv : |partialV D r p| ≤ C*(U^(a+2)+t^(2*n-1)))
    (hpu : |partialU D phi p| ≤ C*U^(-(1:ℝ)))
    (hpv : |partialV D phi p| ≤ C*(U^(a+1)+t^(n-1)*U^(-(1/2):ℝ)))
    (hrvv : |partialV D (partialV D r) p| ≤
      C*(U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2)))
    (hpvv : |partialV D (partialV D phi) p| ≤ C*(U^(2*a+2)+t^(n-2)*U^(-(1/2):ℝ))) :
    let C1 := 2*C^2*(1+K)
    let C2 := 2*(3*C*C1*(1+2*K)+(|L|/2)*C^3+C^2+C^2*(1+2*K))
    |partialV D (partialU D phi) p| ≤ C1*(U^a+t^(n-1)*U^(-(3/2):ℝ)) ∧
    |partialV D (partialV D (partialU D phi)) p| ≤ C2*(U^(2*a+1)+t^(n-2)*U^(-(3/2):ℝ)) := by
  intro C1 C2
  let H := U^(a+2)+t^(2*n-1)
  let R2 := U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2)
  let P1 := U^(a+1)+t^(n-1)*U^(-(1/2):ℝ)
  let P2 := U^(2*a+2)+t^(n-2)*U^(-(1/2):ℝ)
  let F1 := U^a+t^(n-1)*U^(-(3/2):ℝ)
  let F2 := U^(2*a+1)+t^(n-2)*U^(-(3/2):ℝ)
  let iu := U^(-(1:ℝ))
  have hnInv : iu*iu = U^(-(2:ℝ)) := by
    dsimp only [iu]
    rw [← Real.rpow_add hU]; norm_num
  obtain ⟨hP1,hP2,hH,hR2,hP1',hF1'⟩ :=
    third_scalar_mixed_weights hU hU1 ht ht1 ha hn hK hw
  change P1*iu = F1 at hP1
  change P2*iu = F2 at hP2
  change H*U^(-(2:ℝ)) ≤ K*F1 at hH
  change R2*U^(-(2:ℝ)) ≤ (1+2*K)*F2 at hR2
  change U^(a+1)*P1*iu ≤ F2 at hP1'
  change H*F1*iu ≤ (1+2*K)*F2 at hF1'
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hC10 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hiu : 0 ≤ iu := by dsimp only [iu]; positivity
  have hR2i : 0 ≤ R2 := by dsimp only [R2]; positivity
  change |partialV D r p| ≤ C*H at hrv
  change |partialU D phi p| ≤ C*iu at hpu
  change |partialV D phi p| ≤ C*P1 at hpv
  change |partialV D (partialV D r) p| ≤ C*R2 at hrvv
  change |partialV D (partialV D phi) p| ≤ C*P2 at hpvv
  have hf1 : |partialU D (partialV D phi) p| ≤ C1*F1 := by
    have he := (hsol.2.2.2.2.2.2 p hp).1
    have h1 := mul_le_mul hru hpv (abs_nonneg _) hC0
    have h2 := mul_le_mul hrv hpu (abs_nonneg _) (by dsimp only [H]; positivity)
    have hnum : |2*r p*partialU D (partialV D phi) p| ≤ C^2*(P1+H*iu) := by
      rw [he]
      have hs := abs_sub (-(partialU D r p*partialV D phi p)) (partialV D r p*partialU D phi p)
      simp only [abs_neg,abs_mul] at hs
      nlinarith only [hs,h1,h2]
    calc
      _ ≤ 2*(C^2*(P1+H*iu))*iu :=
        divide_wave_abs hU hr hnum
      _ = 2*C^2*(P1*iu+H*(iu*iu)) := by ring
      _ ≤ C1*F1 := by
        rw [hP1,hnInv]
        calc
          _ ≤ 2*C^2*(F1+K*F1) := by gcongr
          _ = _ := by dsimp only [C1]; ring
  have hruv : |partialU D (partialV D r) p| ≤ (|L|/2)*C^2*U^(a+1) := by
    have he := (hsol.2.2.2.2.2.2 p hp).2.1
    have he' : partialU D (partialV D r) p = L*O p*r p/2 := by linarith only [he]
    rw [he',abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (hsol.2.2.2.2.2.1 p hp)]
    calc
      _ ≤ |L| *(C*U^a)*(C*U)/2 := by gcongr
      _ = (|L|/2)*C^2*(U^a*U) := by ring
      _ = _ := by
        have hpow : U^a*U = U^(a+1) := by
          simpa only [Real.rpow_one] using (Real.rpow_add hU a 1).symm
        rw [hpow]
  have hf2 : |partialU D (partialV D (partialV D phi)) p| ≤ C2*F2 := by
    have he := RiiOwnerB.scalarThird_differentiated_wave hsol hcl hp
    have h1 := mul_le_mul hrv hf1 (abs_nonneg _) (by dsimp only [H]; positivity)
    have h2 := mul_le_mul hruv hpv (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul hru hpvv (abs_nonneg _) hC0
    have h4 := mul_le_mul hrvv hpu (abs_nonneg _) (mul_nonneg hC0 hR2i)
    have hnum : |2*r p*partialU D (partialV D (partialV D phi)) p| ≤
        3*C*C1*(H*F1)+(|L|/2)*C^3*(U^(a+1)*P1)+C^2*P2+C^2*(R2*iu) := by
      rw [he]
      have hs1 := abs_sub (-3*partialV D r p*partialU D (partialV D phi) p)
        (partialU D (partialV D r) p*partialV D phi p)
      have hs2 := abs_sub (-3*partialV D r p*partialU D (partialV D phi) p-
        partialU D (partialV D r) p*partialV D phi p) (partialU D r p*partialV D (partialV D phi) p)
      have hs3 := abs_sub (-3*partialV D r p*partialU D (partialV D phi) p-
        partialU D (partialV D r) p*partialV D phi p-partialU D r p*partialV D (partialV D phi) p)
        (partialV D (partialV D r) p*partialU D phi p)
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<3)] at hs1 hs2 hs3
      nlinarith only [hs1,hs2,hs3,h1,h2,h3,h4]
    calc
      _ ≤ 2*(3*C*C1*(H*F1)+(|L|/2)*C^3*(U^(a+1)*P1)+C^2*P2+C^2*(R2*iu))*iu :=
        divide_wave_abs hU hr hnum
      _ = 2*(3*C*C1*(H*F1*iu)+(|L|/2)*C^3*(U^(a+1)*P1*iu)+C^2*(P2*iu)+C^2*(R2*(iu*iu))) := by ring
      _ ≤ C2*F2 := by
        rw [hP2,hnInv]
        calc
          _ ≤ 2*(3*C*C1*((1+2*K)*F2)+(|L|/2)*C^3*F2+C^2*F2+C^2*((1+2*K)*F2)) := by
            gcongr
          _ = _ := by dsimp only [C2]; ring
  have hphi2 := hsol.2.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  rw [← partialU_partialV_comm hphi2 hsol.2.1 hp (hcl hp)]
  have he := Calc.iterate_partialV_partialU_comm hsol.2.1 hcl 2 hsol.2.2.2.2.1 hp
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at he
  rw [he]
  exact ⟨hf1,hf2⟩

end CriticalCollapse.RiiEps
