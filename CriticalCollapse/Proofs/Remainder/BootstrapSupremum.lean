module

public import CriticalCollapse.Proofs.Remainder.ExteriorBootstrap

@[expose] public section
namespace CriticalCollapse.Remainder

/-- EXT-BOOT, EXTE-CLOSE §§3.4–3.5: close the four triangular
inequalities directly for finite weighted suprema. Constants are chosen
before the cone. This avoids adding a bootstrap-validity premise and
retains the two unsuppressed lapse-to-radius-to-scalar couplings. -/
theorem exterior_supremum_closure
    (B1 B3 B4 CD CS E Kω K4 K1 K2 s : ℝ)
    (hB1 : 0 < B1) (hB3 : 0 < B3) (hB4 : 0 < B4) (hCD : 0 < CD)
    (hCS : 0 < CS) (hE : 0 < E) (hKω : 0 < Kω) (hK4 : 0 < K4)
    (hK1 : 0 < K1) (hK2 : 0 < K2) (hs : 0 < s) :
    let M3 := 4*B3
    let M4 := 4*(B4+K4*E*M3)
    let M1 := 4*(CS*B1+K1*M4)
    let M2 := 4*CD
    ∃ U > 0, U ≤ 1 ∧ 0 < M1 ∧ 0 < M2 ∧ 0 < M3 ∧ 0 < M4 ∧
      ∀ x : ℝ, 0 < x → x ≤ U → ∀ X1 X2 X3 X4 : ℝ,
        X3 ≤ B3+Kω*(X1+X2+X3+1)*x^s →
        X4 ≤ B4+K4*E*X3+K4*(CD+X4)*x^s →
        X1 ≤ CS*B1+K1*X4+K1*(CD+X2+X3+X4)*x^s →
        X2 ≤ CD+K2*(CD+X1+X3+X4)*x^s →
        X1 ≤ M1/2 ∧ X2 ≤ M2/2 ∧ X3 ≤ M3/2 ∧ X4 ≤ M4/2 := by
  intro M3 M4 M1 M2
  obtain ⟨U,hU,hU1,hM1,hM2,hM3,hM4,H⟩ :=
    exterior_bootstrap_constants B1 B3 B4 CD CS E Kω K4 K1 K2 s
      hB1 hB3 hB4 hCD hCS hE hKω hK4 hK1 hK2 hs
  refine ⟨U,hU,hU1,hM1,hM2,hM3,hM4,?_⟩
  intro x hx hxU X1 X2 X3 X4 h3 h4 h1 h2
  obtain ⟨b3,b4,b1,b2⟩ := H x hx hxU
  let T := max 1 (max (X1/M1) (max (X2/M2) (max (X3/M3) (X4/M4))))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT : 0 ≤ T := le_trans (by norm_num) hT1
  have h1T : X1/M1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have h2T : X2/M2 ≤ T := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have h3T : X3/M3 ≤ T := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h4T : X4/M4 ≤ T := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hX1 : X1 ≤ T*M1 := (div_le_iff₀ hM1).mp h1T
  have hX2 : X2 ≤ T*M2 := (div_le_iff₀ hM2).mp h2T
  have hX3 : X3 ≤ T*M3 := (div_le_iff₀ hM3).mp h3T
  have hX4 : X4 ≤ T*M4 := (div_le_iff₀ hM4).mp h4T
  have h3' : X3 ≤ T*(M3/2) := by
    apply h3.trans
    calc
      _ ≤ T*(B3+Kω*(M1+M2+M3+1)*x^s) := by
        have hb := mul_le_mul_of_nonneg_left hT1 hB3.le
        have hsum : X1+X2+X3+1 ≤ T*(M1+M2+M3+1) := by linarith only [hX1,hX2,hX3,hT1]
        have hh := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ Kω*x^s)
        nlinarith only [hb,hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left b3 hT
  have h4' : X4 ≤ T*(M4/2) := by
    apply h4.trans
    calc
      _ ≤ T*(B4+K4*E*M3+K4*(CD+M4)*x^s) := by
        have hb := mul_le_mul_of_nonneg_left hT1 hB4.le
        have hlin := mul_le_mul_of_nonneg_left hX3 (mul_nonneg hK4.le hE.le)
        have hsum : CD+X4 ≤ T*(CD+M4) := by nlinarith only [hX4,mul_le_mul_of_nonneg_left hT1 hCD.le]
        have hh := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ K4*x^s)
        nlinarith only [hb,hlin,hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left b4 hT
  have h1' : X1 ≤ T*(M1/2) := by
    apply h1.trans
    calc
      _ ≤ T*(CS*B1+K1*M4+K1*(CD+M2+M3+M4)*x^s) := by
        have hb := mul_le_mul_of_nonneg_left hT1 (mul_nonneg hCS.le hB1.le)
        have hlin := mul_le_mul_of_nonneg_left hX4 hK1.le
        have hsum : CD+X2+X3+X4 ≤ T*(CD+M2+M3+M4) := by
          nlinarith only [hX2,hX3,hX4,mul_le_mul_of_nonneg_left hT1 hCD.le]
        have hh := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ K1*x^s)
        nlinarith only [hb,hlin,hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left b1 hT
  have h2' : X2 ≤ T*(M2/2) := by
    apply h2.trans
    calc
      _ ≤ T*(CD+K2*(CD+M1+M3+M4)*x^s) := by
        have hb := mul_le_mul_of_nonneg_left hT1 hCD.le
        have hsum : CD+X1+X3+X4 ≤ T*(CD+M1+M3+M4) := by
          nlinarith only [hX1,hX3,hX4,hb]
        have hh := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ K2*x^s)
        nlinarith only [hb,hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 hT
  have hTle : T ≤ 1 := by
    have hr1 : X1/M1 ≤ T/2 := (div_le_iff₀ hM1).mpr (by nlinarith only [h1'])
    have hr2 : X2/M2 ≤ T/2 := (div_le_iff₀ hM2).mpr (by nlinarith only [h2'])
    have hr3 : X3/M3 ≤ T/2 := (div_le_iff₀ hM3).mpr (by nlinarith only [h3'])
    have hr4 : X4/M4 ≤ T/2 := (div_le_iff₀ hM4).mpr (by nlinarith only [h4'])
    have hh : T ≤ max 1 (T/2) := by
      dsimp only [T]
      exact max_le_max_left 1 (max_le hr1 (max_le hr2 (max_le hr3 hr4)))
    by_contra! hn
    have hhalf : T/2 < T := by linarith only [hn]
    rcases le_max_iff.mp hh with hh | hh <;> linarith
  exact ⟨h1'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hTle hM1.le]),
    h2'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hTle hM2.le]),
    h3'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hTle hM3.le]),
    h4'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hTle hM4.le])⟩

end CriticalCollapse.Remainder
