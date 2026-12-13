module

public import CriticalCollapse.Proofs.RrChainC.CorrectedOutgoingJets
public import CriticalCollapse.Proofs.RiiOwnerC.RadiusIdentities

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull RrChainC

set_option autoImplicit false

/-- The fourth outgoing derivative on a smooth side, computed using the
two-dimensional derivative domains of the power and corrected charts. -/
theorem rr64B2_fourthOutgoingJet_of_third
    {B D : Set (ℝ × ℝ)} {I J K : Set ℝ}
    {F Fi H : ℝ → ℝ} {f fHat : ℝ × ℝ → ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hB : UniqueDiffOn ℝ B) (hH : ContDiffOn ℝ 3 H J)
    (hJac : ∀ v ∈ J, derivWithin F J v = Real.exp (H v))
    (hf : ContDiffOn ℝ 3 f B)
    (hf₃ : ContDiffOn ℝ 1 (partialV B (partialV B (partialV B f))) B)
    (hData : ∀ p ∈ B, fHat (p.1,F p.2) = f p)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    let g := Real.exp (-H p.2)
    let h₁ := derivWithin H J p.2
    let h₂ := iteratedDerivWithin 2 H J p.2
    let h₃ := iteratedDerivWithin 3 H J p.2
    let V := partialV B
    let Vhat := partialV D
    Vhat (Vhat (Vhat (Vhat fHat))) (p.1,F p.2) =
      g^4*(V (V (V (V f))) p-6*h₁*V (V (V f)) p+
        (11*h₁^2-4*h₂)*V (V f) p+(-6*h₁^3+7*h₁*h₂-h₃)*V f p) := by
  let G := fun q : ℝ × ℝ => Real.exp (-H q.2)
  let j₁ := derivWithin H J
  let j₂ := derivWithin j₁ J
  let E₁ : ℝ × ℝ → ℝ := j₁ ∘ Prod.snd
  let E₂ : ℝ × ℝ → ℝ := j₂ ∘ Prod.snd
  let f₁ := partialV B f
  let f₂ := partialV B f₁
  let f₃ := partialV B f₂
  let F₃ := partialV D (partialV D (partialV D fHat))
  let W := fun q => G q^3*(f₃ q-3*E₁ q*f₂ q+(2*E₁ q^2-E₂ q)*f₁ q)
  have hMap : MapsTo Prod.snd B J := fun q hq => (C.sub hq).2
  have hJ₁ : ContDiffOn ℝ 2 j₁ J := hH.derivWithin C.hg.uniqueDiffOn (by norm_num)
  have hJ₂ : ContDiffOn ℝ 1 j₂ J := hJ₁.derivWithin C.hg.uniqueDiffOn (by norm_num)
  have hG : ContDiffOn ℝ 1 G B :=
    (hH.neg.exp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp contDiffOn_snd hMap
  have hE₁ : ContDiffOn ℝ 1 E₁ B :=
    (hJ₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp contDiffOn_snd hMap
  have hE₂ : ContDiffOn ℝ 1 E₂ B := hJ₂.comp contDiffOn_snd hMap
  have hf₁ : ContDiffOn ℝ 2 f₁ B := contDiffOn_partialV hf hB
  have hf₂ : ContDiffOn ℝ 1 f₂ B := contDiffOn_partialV hf₁ hB
  have hf₁' : ContDiffOn ℝ 1 f₁ B := hf₁.of_le (by norm_num)
  have hf₂' : ContDiffOn ℝ 1 f₂ B := hf₂.of_le (by norm_num)
  have hW : ContDiffOn ℝ 1 W B := (hG.pow 3).mul
    ((hf₃.sub ((contDiffOn_const.mul hE₁).mul hf₂')).add
      (((contDiffOn_const.mul (hE₁.pow 2)).sub hE₂).mul hf₁'))
  have hPull q (hq : q ∈ B) : F₃ (q.1,F q.2) = W q :=
    (rr64b2Seam_correctedOutgoingJets C hB (hH.of_le (by norm_num)) hJac
      (hf.of_le (by norm_num)) hData hq).2.2
  have hTrans := (partials_r_of_reparam (k := 3) C (by norm_num) hB hW hPull hp).2
  have hInv := C.hg.derivWithin_inv_mul (by norm_num) (hMap hp)
  rw [hJac _ (hMap hp)] at hInv
  have hCoef : derivWithin Fi K (F p.2) = G p := by
    dsimp only [G]
    rw [Real.exp_neg, ← one_div]
    exact (eq_div_iff (Real.exp_ne_zero _)).2 hInv
  have hOut : partialV D F₃ (p.1,F p.2) = G p*partialV B W p := by
    simpa only [id_eq, hCoef] using hTrans
  have liftDerivative {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a J) :=
    ((ha.differentiableOn one_ne_zero _ (hMap hp)).hasDerivWithinAt.hasFDerivWithinAt).comp p
      (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := B) (p := p)) hMap
  have dH := liftDerivative (hH.of_le (by norm_num))
  have dE₁ := liftDerivative (show ContDiffOn ℝ 1 j₁ J from hJ₁.of_le (by norm_num))
  have dE₂ := liftDerivative hJ₂
  have dF₁ := (hf₁'.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
  have dF₂ := (hf₂'.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
  have dF₃ := (hf₃.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
  have dW := (dH.neg.exp.pow 3).mul ((dF₃.sub ((dE₁.const_mul 3).mul dF₂)).add
    ((((dE₁.pow 2).const_mul 2).sub dE₂).mul dF₁))
  have hEval := partialV_eq_of_hasFDerivWithinAt dW (hB p hp)
  change partialV B W p = _ at hEval
  change partialV D F₃ (p.1,F p.2) = _
  rw [hOut, hEval]
  simp only [add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply_one,
    smul_eq_mul, nsmul_eq_mul, Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.neg_apply, iteratedDerivWithin_succ, iteratedDerivWithin_zero]
  dsimp only [G, E₁, E₂, Function.comp_apply, j₁, j₂, f₃, f₂, f₁, partialV]
  ring

/-- The smooth-field form of the fourth outgoing chain rule. -/
theorem rr64B2_fourthOutgoingJet
    {B D : Set (ℝ × ℝ)} {I J K : Set ℝ}
    {F Fi H : ℝ → ℝ} {f fHat : ℝ × ℝ → ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hB : UniqueDiffOn ℝ B) (hH : ContDiffOn ℝ 3 H J)
    (hJac : ∀ v ∈ J, derivWithin F J v = Real.exp (H v))
    (hf : ContDiffOn ℝ 4 f B)
    (hData : ∀ p ∈ B, fHat (p.1,F p.2) = f p)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    let g := Real.exp (-H p.2)
    let h₁ := derivWithin H J p.2
    let h₂ := iteratedDerivWithin 2 H J p.2
    let h₃ := iteratedDerivWithin 3 H J p.2
    let V := partialV B
    let Vhat := partialV D
    Vhat (Vhat (Vhat (Vhat fHat))) (p.1,F p.2) =
      g^4*(V (V (V (V f))) p-6*h₁*V (V (V f)) p+
        (11*h₁^2-4*h₂)*V (V f) p+(-6*h₁^3+7*h₁*h₂-h₃)*V f p) :=
  rr64B2_fourthOutgoingJet_of_third C hB hH hJac (hf.of_le (by norm_num))
    (contDiffOn_partialV (contDiffOn_partialV (contDiffOn_partialV hf hB) hB) hB) hData hp

/-- The radius has a differentiable third outgoing jet on a C³ solution
domain by the differentiated Raychaudhuri equation. -/
theorem rr64B2_radiusThirdOutgoingRegularity {B : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ B Ω r φ) :
    ContDiffOn ℝ 1 (partialV B (partialV B (partialV B r))) B := by
  let L := fun p => Real.log (Ω p)
  have hB := hSol.2.1
  have hL : ContDiffOn ℝ 3 L B :=
    hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have hr : ContDiffOn ℝ 3 r B := hSol.2.2.2.1.of_le (by norm_num)
  have hφ := hSol.2.2.2.2.1
  have hLv := contDiffOn_partialV (n := 2) hL hB
  have hrv := contDiffOn_partialV (n := 2) hr hB
  have hφv := contDiffOn_partialV (n := 2) hφ hB
  let rhs := fun p => partialV B L p * partialV B r p - r p * (partialV B φ p)^2
  have hRhs : ContDiffOn ℝ 2 rhs B :=
    (hLv.mul hrv).sub ((hr.of_le (by norm_num)).mul (hφv.pow 2))
  have hEq : EqOn (partialV B (partialV B r)) rhs B :=
    fun p hp => (GtMisc.gt22_pureRadius_equations hSol hp).2
  exact (contDiffOn_partialV (n := 1) hRhs hB).congr (fun p hp => partialV_congr hEq hp)

end CriticalCollapse.Cond
