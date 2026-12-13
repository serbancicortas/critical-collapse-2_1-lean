module

public import CriticalCollapse.Proofs.BnChainB.CompactFirstStripChart
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function B0 B0x287 B0ChainB Elem NCData RrChainB RrChainC Rrx294 DoubleNull

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, L.147–151).
The first-strip chart and inverse estimates hold on both closed sides
for the same prescribed background. The matching trace lies in its
original paper domain, where B0-MONO supplies the positive radius slope.
The left side is bounded on the ambient interval starting at the
power coordinate of the initial cone's centre. -/
theorem bncdCH_first_strip_on_fixed_background
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ {uIn V0 : ℝ}, uIn < 0 → |uIn| ≤ U → 0 < V0 →
    ∀ (Ω2 r φ : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2),
    ∀ {E : Set ℝ}, IsCompact E → E ⊆ Ioc (0 : ℝ) (1/16) →
    (∀ ε ∈ E, ε < eps1 uIn) →
    let c := b0c n
    let a := fun ε => firstStripPowerV c ε uIn
    let l := fun ε => firstStripPowerV c ε (uEps ε)
    let b := fun ε => firstStripPowerV c ε (epsilonSeam c Λ ε)
    let Hhat := fun ε V => ε*(2-ε)*Real.log
      (2*partialV (b0D uIn) (fun p => r (toUV n p)) (uEps ε,outgoingPowerInverse (firstStripIndex c ε) V))
    let H := fun ε V => if l ε < V then Hhat ε V else Hhat ε (l ε)
    let F := fun ε => renormalizedV (H ε) (b ε)
    ∃ B > 0, ∃ K ≥ 1, ∀ ε ∈ E, ∀ L U : ℝ,
      (L = a ε ∧ U = l ε) ∨ (L = l ε ∧ U = b ε) →
      let I := Icc L U
      let J := Icc (F ε L) (F ε U)
      let G := invFunOn (F ε) I
      IsIncrDiffeoOn 4 (F ε) G I J ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∀ V ∈ I, |iteratedDerivWithin j (F ε) I V| ≤ K) ∧
        (∀ W ∈ J, |iteratedDerivWithin j G J W| ≤ K)) ∧
      (∀ V ∈ I, K⁻¹ ≤ derivWithin (F ε) I V) ∧
      (∀ W ∈ J, K⁻¹ ≤ derivWithin G J W) ∧
      ContDiffOn ℝ 3 (fun V => Real.log (derivWithin (F ε) I V)) I ∧
      (∀ j : ℕ, j ≤ 3 → ∀ V ∈ I,
        |iteratedDerivWithin j (fun V' => Real.log (derivWithin (F ε) I V')) I V| ≤ B) := by
  obtain ⟨_,_,K,hK,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U : ℝ := 1 / (K+1)
  have hU : 0 < U := by dsimp [U]; positivity
  have hU1 : U < 1 := (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨U,hU,?_⟩
  intro uIn V0 huIn huSize hV0 Ω2 r φ hSol E hE he hCut
  let c := b0c n
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := b0c_sq_eq n hn
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hIn ε (hε : ε ∈ E) : uIn < uEps ε := by
    have hu := huSize.trans_lt hU1
    rw [abs_of_neg huIn] at hu
    exact ((bn01_between_iff huIn (by linarith) (he hε).1).2 (hCut ε hε)).1
  have hC ε (hε : ε ∈ E) := rrP_parameterShifts hc0 hc1 (he hε).1.le (he hε).2
  have hCe ε (hε : ε ∈ E) : cEps c ε ≠ 0 :=
    sq_pos_iff.mp (by linarith only [(hC ε hε).2.2.2.1])
  have hEnd ε (hε : ε ∈ E) : epsilonSeam c Λ ε < 0 :=
    vCurveEps_neg c Λ ε _ hΛ (hCe ε hε) (uEps_neg (he hε).1)
  have hSpan ε (hε : ε ∈ E) : uEps ε < epsilonSeam c Λ ε := by
    have ha := uEps_neg (he hε).1
    have hx : |uEps ε| ≤ U := by
      rw [abs_of_neg huIn] at huSize
      rw [abs_of_neg ha]
      exact (neg_le_neg (hIn ε hε).le).trans huSize
    have hp : |uEps ε|^((cEps c ε)^2+1) ≤ |uEps ε| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (abs_pos.mpr ha.ne) (hx.trans hU1.le)
        (show (1:ℝ) ≤ (cEps c ε)^2+1 by nlinarith only [sq_nonneg (cEps c ε)])
    have hKU : K*U < 1 := by
      dsimp [U]
      rw [mul_one_div,div_lt_iff₀ (by positivity)]
      linarith
    have hsmall : curveCoeffEps c Λ ε*|uEps ε|^((cEps c ε)^2+1) < 1 :=
      (mul_le_mul (hCoeff c ε hc (he hε).1.le (he hε).2).2
        (hp.trans hx) (Real.rpow_nonneg (abs_nonneg _) _) hK.le).trans_lt hKU
    change uEps ε < vCurveEps c Λ ε (uEps ε)
    rw [RrChainA.rrP_curveFormula (hCe ε hε)]
    rw [show (cEps c ε)^2+2 = ((cEps c ε)^2+1)+1 by ring,
      Real.rpow_add (abs_pos.mpr ha.ne), Real.rpow_one, ← mul_assoc]
    have hm := mul_lt_mul_of_pos_right hsmall (abs_pos.mpr ha.ne)
    rw [one_mul] at hm
    simpa only [abs_of_neg ha,neg_neg] using neg_lt_neg hm
  have hMono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hSol
  apply bncdCH_compact_first_strip hn hΛ hc hE he (uniqueDiffOn_b0D huIn)
    (hSol.2.1 4).2.1 (fun p hp => (by norm_num : (0:ℝ) < 1/2).trans_le (hMono p hp).2.1)
    hSpan
  · intro ε hε v hv
    exact ⟨(hIn ε hε).le,hv.1,hv.2.trans_lt (hEnd ε hε)⟩
  · intro ε hε
    have hm : 0 < firstStripIndex c ε := by
      unfold firstStripIndex
      exact one_div_pos.mpr (mul_pos (by norm_num)
        (sub_pos.mpr ((hC ε hε).2.2.2.2.1.trans_lt hc1)))
    change -|uIn|^(1/(2*firstStripIndex c ε)) < -|uEps ε|^(1/(2*firstStripIndex c ε))
    apply neg_lt_neg
    apply Real.rpow_lt_rpow (abs_nonneg _)
    · rw [abs_of_neg huIn,abs_of_neg (uEps_neg (he hε).1)]
      exact neg_lt_neg (hIn ε hε)
    · positivity

end CriticalCollapse.BnChainB
