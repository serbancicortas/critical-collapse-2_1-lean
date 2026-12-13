module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder

/-- EXT-BOOT (EXTE-CLOSE L151–181): choose M3, M4, M1 and M2
in the reviewed noncircular order, then one positive power cutoff.
The four unsuppressed boundary/coupling terms and all small couplings
are retained. Neither the constants nor the cutoff depend on epsilon. -/
theorem exterior_bootstrap_constants
    (B1 B3 B4 CD CS E Kω K4 K1 K2 s : ℝ)
    (hB1 : 0 < B1) (hB3 : 0 < B3) (hB4 : 0 < B4) (hCD : 0 < CD)
    (hCS : 0 < CS) (hE : 0 < E) (hKω : 0 < Kω) (hK4 : 0 < K4)
    (hK1 : 0 < K1) (hK2 : 0 < K2) (hs : 0 < s) :
    let M3 := 4*B3
    let M4 := 4*(B4+K4*E*M3)
    let M1 := 4*(CS*B1+K1*M4)
    let M2 := 4*CD
    ∃ U > 0, U ≤ 1 ∧ 0 < M1 ∧ 0 < M2 ∧ 0 < M3 ∧ 0 < M4 ∧
      ∀ x : ℝ, 0 < x → x ≤ U →
        B3+Kω*(M1+M2+M3+1)*x^s ≤ M3/2 ∧
        B4+K4*E*M3+K4*(CD+M4)*x^s ≤ M4/2 ∧
        CS*B1+K1*M4+K1*(CD+M2+M3+M4)*x^s ≤ M1/2 ∧
        CD+K2*(CD+M1+M3+M4)*x^s ≤ M2/2 := by
  intro M3 M4 M1 M2
  have hM3 : 0 < M3 := by dsimp [M3]; positivity
  have hM4 : 0 < M4 := by dsimp [M4]; positivity
  have hM1 : 0 < M1 := by dsimp [M1]; positivity
  have hM2 : 0 < M2 := by dsimp [M2]; positivity
  let L3 := Kω*(M1+M2+M3+1)
  let L4 := K4*(CD+M4)
  let L1 := K1*(CD+M2+M3+M4)
  let L2 := K2*(CD+M1+M3+M4)
  have hL3 : 0 < L3 := by dsimp [L3]; positivity
  have hL4 : 0 < L4 := by dsimp [L4]; positivity
  have hL1 : 0 < L1 := by dsimp [L1]; positivity
  have hL2 : 0 < L2 := by dsimp [L2]; positivity
  let σ := min (M3/(4*L3)) (min (M4/(4*L4)) (min (M1/(4*L1)) (M2/(4*L2))))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let U := min 1 (σ^(s⁻¹))
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨U,hU,min_le_left _ _,hM1,hM2,hM3,hM4,?_⟩
  intro x hx hxU
  have hxσ : x^s ≤ σ := by
    have hh := Real.rpow_le_rpow hx.le (hxU.trans (min_le_right _ _)) hs.le
    rwa [Real.rpow_inv_rpow hσ.le hs.ne'] at hh
  have hs3 : σ ≤ M3/(4*L3) := min_le_left _ _
  have hs4 : σ ≤ M4/(4*L4) := (min_le_right _ _).trans (min_le_left _ _)
  have hs1 : σ ≤ M1/(4*L1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hs2 : σ ≤ M2/(4*L2) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have h3 := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hL3)).mp (hxσ.trans hs3)
  have h4 := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hL4)).mp (hxσ.trans hs4)
  have h1 := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hL1)).mp (hxσ.trans hs1)
  have h2 := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hL2)).mp (hxσ.trans hs2)
  change x^s*(4*(Kω*(M1+M2+M3+1))) ≤ M3 at h3
  change x^s*(4*(K4*(CD+M4))) ≤ M4 at h4
  change x^s*(4*(K1*(CD+M2+M3+M4))) ≤ M1 at h1
  change x^s*(4*(K2*(CD+M1+M3+M4))) ≤ M2 at h2
  have e3 : M3 = 4*B3 := rfl
  have e4 : M4 = 4*(B4+K4*E*M3) := rfl
  have e1 : M1 = 4*(CS*B1+K1*M4) := rfl
  have e2 : M2 = 4*CD := rfl
  exact ⟨by nlinarith only [h3,e3],by nlinarith only [h4,e4],
    by nlinarith only [h1,e1],by nlinarith only [h2,e2]⟩

end CriticalCollapse.Remainder
