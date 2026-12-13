module

public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.RrChainE.SharpnessInitialCone
public import CriticalCollapse.Proofs.RrChainE.SharpnessTerminalRatios

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

set_option autoImplicit false

/-- Invert the corrected outgoing operator in RR-64-B. The first-order
term in the mixed radius jet is the radius wave equation. -/
theorem rrF1FA_restore_jets {Λ : ℝ} {T : Set (ℝ × ℝ)}
    {Ω R P : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ T Ω R P)
    (hCl : T ⊆ closure (interior T)) {q : ℝ × ℝ} (hq : q ∈ T) (H j : ℝ) :
    let Q := fun f => (Real.exp (-H))^2*
      (partialV T (partialV T f) q-j*partialV T f q)
    partialV T (partialV T R) q = Real.exp (2*H)*Q R+j*partialV T R q ∧
    partialU T (partialV T (partialV T R)) q =
      Real.exp (2*H)*Q (partialU T R)+j*(Λ*Ω q*R q/2) ∧
    Real.sqrt (R q)*partialV T (partialV T P) q =
      Real.exp (2*H)*(Real.sqrt (R q)*Q P)+j*(Real.sqrt (R q)*partialV T P q) := by
  intro Q
  have hInv : Real.exp (2*H)*(Real.exp (-H))^2 = 1 := by
    rw [pow_two,← mul_assoc,← Real.exp_add,← Real.exp_add,
      show 2*H+-H+-H = 0 by ring,Real.exp_zero]
  have hBase (f : ℝ × ℝ → ℝ) :
      partialV T (partialV T f) q = Real.exp (2*H)*Q f+j*partialV T f q := by
    dsimp only [Q]
    rw [← mul_assoc,hInv]
    ring
  have hComm : partialV T (partialU T R) q = partialU T (partialV T R) q :=
    Calc.partialV_partialU_comm hSol.2.1 hCl (hSol.2.2.2.1.of_le (by norm_num)) hq
  have hComm₂ := Calc.iterate_partialV_partialU_comm hSol.2.1 hCl 2
    (hSol.2.2.2.1.of_le (by norm_num)) hq
  change partialV T (partialV T (partialU T R)) q =
    partialU T (partialV T (partialV T R)) q at hComm₂
  have hWave := (hSol.2.2.2.2.2.2 q hq).2.1
  have hMixed : partialV T (partialU T R) q = Λ*Ω q*R q/2 := by
    rw [hComm]
    linarith only [hWave]
  refine ⟨hBase R,?_,?_⟩
  · have h := hBase (partialU T R)
    rwa [hComm₂,hMixed] at h
  · linear_combination Real.sqrt (R q) * hBase P

/-- A positive first radius derivative gives a signed lower bound when
the terminal correction dominates the remainder. The other two jets
use the absolute form of the same estimate. -/
theorem rrF1FA_terminal_ratio
    {X s a eps δ k l C B w jet good anomaly first : ℝ}
    (hX : 0 < X) (hδ : 0 < δ) (he : 0 < eps) (heδ : eps ≤ 2*δ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hScale : X^(s+1) = δ*eps) (hPert : X^(a+1) ≤ 2*δ*eps)
    (hsmall : 8*C*(1+B)*δ ≤ k*l) (_hw : 0 ≤ w)
    {p : ℝ} (hMajor : w ≤ (1+B)*(X^(p+(a+1))+eps^2*X^p))
    (hJ : jet = good+anomaly*first)
    (hAnom : k*eps ≤ anomaly) (hFirst : l*X^p ≤ |first|)
    (hGood : |good| ≤ C*w) :
    let k' := k*l/(8*(1+B))
    (k'*eps/X^(s+1))*w ≤ |jet| ∧
      (0 ≤ first → (k'*eps/X^(s+1))*w ≤ jet) := by
  intro k'
  have hp : 0 < X^p := Real.rpow_pos_of_pos hX _
  have hremainder : X^(p+(a+1))+eps^2*X^p ≤ 4*δ*eps*X^p := by
    rw [Real.rpow_add hX]
    have h1 := mul_le_mul_of_nonneg_left hPert hp.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heδ he.le) hp.le
    linarith only [h1,h2]
  have hW : w ≤ (1+B)*(4*δ*eps*X^p) :=
    hMajor.trans (mul_le_mul_of_nonneg_left hremainder (by positivity))
  have hE : |good| ≤ (k*l/2)*eps*X^p := by
    apply hGood.trans ((mul_le_mul_of_nonneg_left hW hC).trans ?_)
    have h := mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ eps*X^p by positivity)
    linarith only [h]
  have hA : (k*l)*eps*X^p ≤ |anomaly*first| := by
    rw [abs_mul,abs_of_nonneg ((mul_nonneg hk.le he.le).trans hAnom)]
    calc
      _ = (k*eps)*(l*X^p) := by ring
      _ ≤ _ := mul_le_mul hAnom hFirst (by positivity) ((mul_nonneg hk.le he.le).trans hAnom)
  have hw' : (k'*eps/X^(s+1))*w ≤ (k*l/2)*eps*X^p := by
    have hB' : 0 < 1+B := by positivity
    rw [hScale]
    calc
      _ ≤ (k'*eps/(δ*eps))*((1+B)*(4*δ*eps*X^p)) :=
        mul_le_mul_of_nonneg_left hW (by dsimp [k']; positivity)
      _ = _ := by dsimp [k']; field_simp; ring
  constructor
  · have hSum : |anomaly*first| ≤ |jet| + |good| := by
      have hDiff : anomaly*first = jet + -good := by linarith only [hJ]
      rw [hDiff]
      simpa only [abs_neg] using abs_add_le jet (-good)
    exact hw'.trans (by linarith only [hSum,hA,hE])
  · intro hFirst₀
    rw [abs_of_nonneg (mul_nonneg ((mul_nonneg hk.le he.le).trans hAnom) hFirst₀)] at hA
    exact hw'.trans (by linarith only [hA,hE,hJ,neg_abs_le good])

end CriticalCollapse.Cond
