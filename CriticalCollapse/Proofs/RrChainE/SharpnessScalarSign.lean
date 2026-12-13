module

public import CriticalCollapse.Proofs.RrChainC.FirstStripComparison

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set NCData Rrx294 RrChainA

/-- Graph node RR-F1-FA (RR-F1-DOWNSTREAM §3.3 and review R2):
the incoming scalar derivative has a uniform signed lower bound on
the first strip once its first-order remainder is bounded. The small
incoming threshold depends on the remainder coefficient and the fixed
index, and is chosen before the epsilon parameter. -/
theorem rrF1FA_scalarSign {n : ℕ} (hn : 4 ≤ n) {A : ℝ} (hA : 1 ≤ A) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ c eps U φu : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 ≤ eps → eps ≤ 1/16 → 0 < U → U ≤ U0 →
      |φu-cEps c eps/U| ≤ A*U^(1-alphaEps c eps) →
      abs (cEps c eps / |cEps c eps|) = 1 ∧
        (1/4)/U ≤ (cEps c eps / |cEps c eps|)*φu := by
  let a := (2*(n : ℝ)-1)/(2*(n : ℝ))
  let beta := 2-a*(a+1)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 0 < 2*(n : ℝ) := by positivity
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hn2.le
  have ha1 : a < 1 := (div_lt_iff₀ hn2).mpr (by linarith)
  have hβ : 0 < beta := by
    dsimp only [beta]
    nlinarith only [mul_pos (sub_pos.mpr ha1) (show 0 < a+2 by linarith)]
  have hA0 : 0 < A := by linarith
  let K := 1/(4*A)
  have hK : 0 < K := by dsimp only [K]; positivity
  let U0 := min 1 (K^beta⁻¹)
  refine ⟨U0,lt_min zero_lt_one (Real.rpow_pos_of_pos hK _),min_le_left _ _,?_⟩
  intro c eps U φu hc he he16 hU hU0 hφ
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hs := rrP_parameterShifts hc0 hc1 he he16
  let ce := cEps c eps
  have hce : (1/2 : ℝ) ≤ |ce| := by
    by_contra! hh
    have hp : |ce|^2 < (1/2 : ℝ)^2 :=
      sq_lt_sq' (by linarith [abs_nonneg ce]) hh
    rw [sq_abs] at hp
    change (cEps c eps)^2 < _ at hp
    linarith only [hs.2.2.2.1,hp]
  have hcePos : 0 < |ce| := by linarith
  have hExp : beta ≤ 2-alphaEps c eps := by
    change 2-a*(a+1) ≤ _
    rw [show a = c^2 from hc.symm]
    linarith only [hs.2.2.2.2.2.1]
  have hU1 := hU0.trans (min_le_left 1 (K^beta⁻¹))
  have hUK : U^beta ≤ K := by
    calc
      _ ≤ (K^beta⁻¹)^beta :=
        Real.rpow_le_rpow hU.le (hU0.trans (min_le_right 1 (K^beta⁻¹))) hβ.le
      _ = _ := Real.rpow_inv_rpow hK.le hβ.ne'
  have hSmall : A*U^(2-alphaEps c eps) ≤ 1/4 := by
    calc
      _ ≤ A*U^beta := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 hExp) hA0.le
      _ ≤ A*K := mul_le_mul_of_nonneg_left hUK hA0.le
      _ = _ := by dsimp only [K]; field_simp
  have hScale : U^(1-alphaEps c eps)*U = U^(2-alphaEps c eps) := by
    calc
      _ = U^(1-alphaEps c eps)*U^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hU]; congr 1; ring
  have hErr : A*U^(1-alphaEps c eps) ≤ (1/4)/U := by
    apply (le_div_iff₀ hU).mpr
    rw [mul_assoc,hScale]
    exact hSmall
  let σ := ce / |ce|
  have hσ : |σ| = 1 := by dsimp only [σ]; rw [abs_div,abs_abs,div_self hcePos.ne']
  have hLead : σ*(ce/U) = |ce|/U := by
    have hprod : σ*ce = |ce| := by
      dsimp only [σ]
      calc
        _ = ce^2/|ce| := by ring
        _ = |ce| := (div_eq_iff hcePos.ne').mpr (by rw [← sq_abs,pow_two])
    calc
      _ = (σ*ce)/U := by ring
      _ = _ := by rw [hprod]
  have hE : σ*(ce/U-φu) ≤ (1/4)/U := (le_abs_self _).trans (by
    rw [abs_mul,hσ,one_mul,abs_sub_comm]
    exact hφ.trans hErr)
  have hLeadLower : (1/2)/U ≤ |ce|/U := div_le_div_of_nonneg_right hce hU.le
  refine ⟨hσ,?_⟩
  change (1/4)/U ≤ σ*φu
  rw [mul_sub,hLead] at hE
  linarith only [hE,hLeadLower,show (1/2)/U = 2*((1/4)/U) by ring]

end CriticalCollapse.RrChainE
