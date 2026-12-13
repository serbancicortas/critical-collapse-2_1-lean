module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarCoefficientLogs

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- IIF-PHI analytic coefficient assembly (II-F-CLOSE section 4.3).
One coefficient, fixed before the point, bounds all six coefficients of
TP/TQ. Only the incoming power loses theta in the own outgoing chart;
the common chart retains its separate logarithmic factor. These are
analytic radius/logarithm inputs, not named graph predecessors. -/
theorem iifPhi_uniform_scalar_coefficients
    {a theta R M N L A : ℝ} (ha : a ≤ 1)
    (ht : 0 < theta) (ht8 : theta ≤ 1/8)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ U Y eps r re u ue v ve mu ell ellTotal : ℝ,
        0 < U → U ≤ 1 → 0 ≤ Y → 0 ≤ eps → eps ≤ 1 →
        0 ≤ a+1-theta → U/3 ≤ r → U/4 ≤ re → |u| ≤ 1 →
        0 < v → 0 < ve → 0 < mu →
        1 ≤ ellTotal → ell ≤ ellTotal →
        ell ≤ theta⁻¹*U^(-theta) →
        eps*ell ≤ L → eps*ellTotal ≤ L →
        |re-r| ≤ R*eps*U^(a+2-theta) →
        |ue-u| ≤ R*eps*U^(2-theta) →
        v ≤ A*(U^(a+2)+Y) →
        |Real.log (mu*ve)-Real.log v| ≤ M*eps*ell →
        |Real.log mu| ≤ N*eps*ellTotal →
        |ue/re*mu⁻¹| ≤ C*U⁻¹ ∧
        |ue/re*mu⁻¹-u/r| ≤ C*eps*U⁻¹*ellTotal ∧
        |ve/re-v/r| ≤ C*eps*U⁻¹*(U^(a+2)+Y)*ellTotal ∧
        |mu*ve/re| ≤ C*(U^(a+1)+Y*U^(-1:ℝ)) ∧
        |ue/re-u/r| ≤ C*eps*U^(a-theta) ∧
        |mu*ve/re-v/r| ≤ C*eps*(U^(a+1-theta)+Y*U^(-1-theta)) := by
  let C1 := 4*(1+R)*Real.exp (N*L)
  let C2 := 16*R*Real.exp (N*L)+3*Real.exp (N*L)*N
  let C3 := 4*A*(Real.exp ((M+N)*L)*(M+N)+3*R)
  let C4 := 4*Real.exp (M*L)*A
  let C5 := 16*R
  let C6 := 4*A*(Real.exp (M*L)*M*theta⁻¹+3*R)
  let C := 1+C1+C2+C3+C4+C5+C6
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
  have hC4 : 0 ≤ C4 := by dsimp [C4]; positivity
  have hC5 : 0 ≤ C5 := by dsimp [C5]; positivity
  have hC6 : 0 ≤ C6 := by dsimp [C6]; positivity
  have hc1 : C1 ≤ C := by dsimp [C]; linarith
  have hc2 : C2 ≤ C := by dsimp [C]; linarith
  have hc3 : C3 ≤ C := by dsimp [C]; linarith
  have hc4 : C4 ≤ C := by dsimp [C]; linarith
  have hc5 : C5 ≤ C := by dsimp [C]; linarith
  have hc6 : C6 ≤ C := by dsimp [C]; linarith
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro U Y eps r re u ue v ve mu ell ellTotal hU hU1 hY he he1 hExp hr hre hu
    hv hve hmu hEll hEllCompare hLogPower hOwnScale hTotalScale hDiff hDiffU hV hLog hLogMu
  have hIncoming := iifPhi_incoming_coefficients_from_logs hU hU1 ha
    (by linarith only [ht8] : theta ≤ 2) hExp he he1 hR hN hEll hmu
    hTotalScale hLogMu hr hre hu hDiff hDiffU
  have hOutgoing := iifPhi_outgoing_coefficients_from_logs hU hU1 hR he hM hN
    (show 0 ≤ A*(U^(a+2)+Y) by positivity) hEll hExp hr hre hv hve hmu
    hOwnScale hTotalScale hLog hLogMu hEllCompare hDiff hV
  have hIncomingOwn := iifPhi_incoming_radius_coefficients hU hU1 ha
    (by linarith only [ht8] : theta ≤ 2) he he1 hR hr hre hu hDiff hDiffU
  have hTotal0 : 0 ≤ ellTotal := le_trans (by norm_num) hEll
  have hPowDivide (x : ℝ) : (U^(a+2)+Y)/U*U^x = U^(a+1+x)+Y*U^(x-1) := by
    calc
      _ = U^(a+2+x)/U+Y*(U^x/U) := by rw [Real.rpow_add hU (a+2) x]; ring
      _ = U^((a+2+x)-1)+Y*U^(x-1) := by
        simp only [Real.rpow_sub hU,Real.rpow_one]
      _ = _ := by congr 2; ring
  have hDivide : (U^(a+2)+Y)/U = U^(a+1)+Y*U^(-1:ℝ) := by
    simpa only [Real.rpow_zero,mul_one,add_zero,zero_sub] using hPowDivide 0
  have hPower : U^(a+1-theta) ≤ U^(-theta) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [hExp,ht])
  have hBracket : Real.exp (M*L)*M*eps*ell+3*R*eps*U^(a+1-theta) ≤
      (Real.exp (M*L)*M*theta⁻¹+3*R)*eps*U^(-theta) := by
    have h1 := mul_le_mul_of_nonneg_left hLogPower
      (show 0 ≤ Real.exp (M*L)*M*eps by positivity)
    have h2 := mul_le_mul_of_nonneg_left hPower (show 0 ≤ 3*R*eps by positivity)
    nlinarith only [h1,h2]
  refine ⟨hIncoming.2.2.1.trans (by dsimp [C1] at hc1; gcongr),
    hIncoming.2.2.2.trans (by dsimp [C2] at hc2; gcongr),?_,?_,
    hIncomingOwn.2.trans (by dsimp [C5] at hc5; gcongr),?_⟩
  · have hh := hOutgoing.2.2
    have hEq : (4*(A*(U^(a+2)+Y))/U)*
        (Real.exp ((M+N)*L)*(M+N)+3*R)*eps*ellTotal =
        C3*eps*U⁻¹*(U^(a+2)+Y)*ellTotal := by dsimp [C3]; ring
    rw [hEq] at hh
    exact hh.trans (by gcongr)
  · have hEq : 4*Real.exp (M*L)*(A*(U^(a+2)+Y))/U =
        C4*(U^(a+1)+Y*U^(-1:ℝ)) := by
      dsimp [C4]
      rw [show 4*Real.exp (M*L)*(A*(U^(a+2)+Y))/U =
        (4*Real.exp (M*L)*A)*((U^(a+2)+Y)/U) by ring,hDivide]
    rw [hEq] at hOutgoing
    exact hOutgoing.1.trans (by gcongr)
  · have hh := hOutgoing.2.1.trans
      (mul_le_mul_of_nonneg_left hBracket (show 0 ≤ 4*(A*(U^(a+2)+Y))/U by positivity))
    have hEq : (4*(A*(U^(a+2)+Y))/U)*
        ((Real.exp (M*L)*M*theta⁻¹+3*R)*eps*U^(-theta)) =
        C6*eps*(U^(a+1-theta)+Y*U^(-1-theta)) := by
      calc
        _ = C6*eps*(((U^(a+2)+Y)/U)*U^(-theta)) := by dsimp [C6]; ring
        _ = _ := by rw [hPowDivide]; congr 2 <;> congr 1 <;> ring
    rw [hEq] at hh
    exact hh.trans (by gcongr)

end CriticalCollapse.MiscBGB
