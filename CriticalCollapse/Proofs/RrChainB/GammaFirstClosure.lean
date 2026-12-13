module

public import CriticalCollapse.Proofs.RrChainB.LogDifferenceJets
public import CriticalCollapse.Proofs.RrChainB.GammaConclusion
public import CriticalCollapse.Proofs.RiEps.Gamma

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-63-E (RIEPS-CLOSE sections 4.2–4.3): both outgoing
orders follow from the logarithmic remainder and the background bounds.
The scaling correction is retained. The exponential bound follows from
ε log X, and the output coefficient precedes every point and parameter.
These are analytic suppliers, not named predecessor fragments. -/
theorem rr63E_firstGammaClosure (BG BL BX BE W : ℝ)
    (hBG : 0 ≤ BG) (hBL : 0 ≤ BL) (hBX : 0 ≤ BX) (hBE : 0 ≤ BE) :
    ∃ C > 0, ∀ theta eps X V s : ℝ,
    theta ∈ Ioc (0 : ℝ) 1 → eps ∈ Icc (0 : ℝ) 1 → 1 ≤ X → 0 < V →
    eps*Real.log X ≤ W →
    ∀ (D : Set (ℝ × ℝ)) (g ge : ℝ × ℝ → ℝ),
    UniqueDiffOn ℝ D → ContDiffOn ℝ 2 g D → ContDiffOn ℝ 2 ge D →
    (∀ q ∈ D, 0 < g q) → (∀ q ∈ D, 0 < ge q) →
    ∀ p ∈ D,
    |g p| ≤ BG*X^s →
    |Real.log (g p/2)| ≤ BL*(1+Real.log X) →
    |partialV D (fun q => Real.log (g q)) p| ≤ BL/V →
    |logarithmicGammaDifference g ge eps p| ≤ BX*eps →
    |partialV D (logarithmicGammaDifference g ge eps) p| ≤ BE*eps/V →
    |ge p-g p| ≤ C*theta⁻¹*eps*X^(s+4*theta) ∧
    |partialV D (fun q => ge q-g q) p| ≤
      C*theta⁻¹*eps*V⁻¹*X^(s+4*theta) := by
  let A := BX+2*BL
  let M := A*(1+W)
  let C := 1+BG*Real.exp M*(A+BL*A+BE+2*BL)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro theta eps X V s ht heps hX hV hwidth D g ge hD hG hGE hg he p hp
    hgamma hlog hlogv hell hellv
  have he0 : 0 ≤ eps := heps.1
  have he1 : eps ≤ 1 := heps.2
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  let Xi := fun q => Real.log (ge q)-Real.log (g q)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hXiId : Xi p = logarithmicGammaDifference g ge eps p-
      eps*(2-eps)*Real.log (g p/2) := by
    dsimp [Xi,logarithmicGammaDifference]
    rw [Real.log_div (hg p hp).ne' (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hscale : |eps*(2-eps)| ≤ 2*eps := by
    rw [abs_of_nonneg (mul_nonneg heps.1 (by linarith only [heps.2]))]
    nlinarith only [sq_nonneg eps]
  have hXi : |Xi p| ≤ A*eps*(1+Real.log X) := by
    rw [hXiId]
    calc
      _ ≤ |logarithmicGammaDifference g ge eps p|+
          |eps*(2-eps)*Real.log (g p/2)| := abs_sub _ _
      _ ≤ BX*eps+(2*eps)*(BL*(1+Real.log X)) := by rw [abs_mul]; gcongr
      _ ≤ _ := by dsimp [A]; nlinarith only [mul_nonneg (mul_nonneg hBX heps.1) hlogX]
  have hXiM : |Xi p| ≤ M := hXi.trans (by
    dsimp [M]
    have hw : eps*(1+Real.log X) ≤ 1+W := by nlinarith only [hwidth,heps.2]
    nlinarith only [mul_le_mul_of_nonneg_left hw hA])
  have hQ : 1 ≤ X^theta := Real.one_le_rpow hX ht.1.le
  have hK : 1 ≤ theta⁻¹ := (one_le_inv₀ ht.1).mpr ht.2
  have hK0 : 0 ≤ theta⁻¹ := inv_nonneg.mpr ht.1.le
  have hpow : 0 ≤ X^s := Real.rpow_nonneg (by linarith only [hX]) _
  have hE : |Real.exp (Xi p)-1| ≤ Real.exp M*A*eps*theta⁻¹*X^theta := by
    calc
      _ ≤ Real.exp M*|Xi p| := exp_sub_one_le_of_abs_le hXiM
      _ ≤ Real.exp M*(A*eps*(1+Real.log X)) := by gcongr
      _ ≤ Real.exp M*(A*eps*(theta⁻¹*X^theta)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (one_add_log_le_rpow hX ht.1 ht.2) (mul_nonneg hA he0))
          (Real.exp_pos M).le
      _ = _ := by ring
  have hExp : Real.exp (Xi p) ≤ Real.exp M :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hXiM)
  have hXiv : |partialV D Xi p| ≤ (BE+2*BL)*eps/V := by
    rw [(rr63Dc2E2_relativeLogJets (eps := eps) hD hG hGE hg he hp).1]
    calc
      _ ≤ |partialV D (logarithmicGammaDifference g ge eps) p|+
          |eps*(2-eps)*partialV D (fun q => Real.log (g q)) p| := abs_sub _ _
      _ ≤ BE*eps/V+(2*eps)*(BL/V) := by rw [abs_mul]; gcongr
      _ = _ := by ring
  have hgv : |partialV D g p| ≤ BG*BL*X^s/V := by
    have hdg := hG.differentiableOn (by norm_num) p hp
    have hid := GT03.partialV_log (hD p hp) hdg (hg p hp).ne'
    have heq : partialV D g p = g p*partialV D (fun q => Real.log (g q)) p := by
      rw [hid]; field_simp [(hg p hp).ne']
    rw [heq,abs_mul]
    calc
      _ ≤ (BG*X^s)*(BL/V) := by gcongr
      _ = _ := by ring
  have hQ4 : X^theta ≤ X^(4*theta) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith only [ht.1])
  have hfac : 1 ≤ theta⁻¹*X^(4*theta) :=
    one_le_mul_of_one_le_of_one_le hK (hQ.trans hQ4)
  have hcoef0 : BG*Real.exp M*A ≤ C := by
    dsimp [C]
    have := mul_nonneg (mul_nonneg hBG (Real.exp_pos M).le)
      (show 0 ≤ BL*A+BE+2*BL by positivity)
    nlinarith only [this]
  have hcoef1 : BG*Real.exp M*(BL*A+BE+2*BL) ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg (mul_nonneg hBG (Real.exp_pos M).le) hA]
  constructor
  · have hid : ge p-g p = g p*(Real.exp (Xi p)-1) := by
      dsimp [Xi]; rw [Real.exp_sub,Real.exp_log (he p hp),Real.exp_log (hg p hp)]
      field_simp [(hg p hp).ne']
    rw [hid,abs_mul]
    calc
      _ ≤ (BG*X^s)*(Real.exp M*A*eps*theta⁻¹*X^theta) := by gcongr
      _ = BG*Real.exp M*A*theta⁻¹*eps*(X^s*X^theta) := by ring
      _ ≤ C*theta⁻¹*eps*(X^s*X^(4*theta)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx]
  · rw [gamma_log_conversion_partialV (hD p hp)
      (hG.differentiableOn (by norm_num) p hp)
      (hGE.differentiableOn (by norm_num) p hp) (hg p hp) (he p hp)]
    calc
      _ ≤ |partialV D g p*(Real.exp (Xi p)-1)|+
          |g p*Real.exp (Xi p)*partialV D Xi p| := abs_add_le _ _
      _ ≤ (BG*BL*X^s/V)*(Real.exp M*A*eps*theta⁻¹*X^theta)+
          (BG*X^s)*Real.exp M*((BE+2*BL)*eps/V) := by
        simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
        gcongr
      _ ≤ (BG*BL*X^s/V)*(Real.exp M*A*eps*theta⁻¹*X^(4*theta))+
          ((BG*X^s)*Real.exp M*((BE+2*BL)*eps/V))*(theta⁻¹*X^(4*theta)) := by
        apply add_le_add
        · gcongr
        · exact le_mul_of_one_le_right (by positivity) hfac
      _ = BG*Real.exp M*(BL*A+BE+2*BL)*theta⁻¹*eps*V⁻¹*(X^s*X^(4*theta)) := by ring
      _ ≤ C*theta⁻¹*eps*V⁻¹*(X^s*X^(4*theta)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx]

end CriticalCollapse.RrChainB
