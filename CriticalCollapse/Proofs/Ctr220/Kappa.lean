module

public import CriticalCollapse.Proofs.Inv216.Cone
public import CriticalCollapse.Proofs.GtCt14d.RegularizedRadius
public import CriticalCollapse.Proofs.GtCt14d.ScalarSource
public import CriticalCollapse.Proofs.GtCt14c.BallLower
public import CriticalCollapse.Proofs.CtxSmall3.Kappa
public import CriticalCollapse.Proofs.Ctx202.Difference

/-!
# GT-CT-MAIN#contraction: lower-order constant `𝔨_K` on the GT-CT-14 ball

 (step 4', item 1): for `X ∈ 𝔅(𝐌_K)` the lower-order constant
`𝔨(X,Δ_J) = max(1,|Λ|,|r|₁,|r|₂,|ω|₀,|ω|₁,|φ|₁,‖Q‖₀,|Q|₁,e^{|ω|₀})` is at most
`𝔨_K := max(4,|Λ|,K+1)`.
-/

@[expose] public section
namespace CriticalCollapse.Ctr220
open Set GtCt14 Loc4 Loc4b CtxSmall3

/-- Transfer of ball membership along agreement on `Δ_J` of the three fields. -/
theorem ball_congr {Λ δ M : ℝ} {F : ℝ → ℝ} {X Y : Triple}
    (hX : X ∈ gtCt14Ball Λ 0 δ F M)
    (h1 : EqOn X.1 Y.1 (deltaJ 0 δ)) (h2 : EqOn X.2.1 Y.2.1 (deltaJ 0 δ))
    (h3 : EqOn X.2.2 Y.2.2 (deltaJ 0 δ)) : Y ∈ gtCt14Ball Λ 0 δ F M := by
  set D := deltaJ 0 δ with hD
  have p1 : ∀ d, EqOn (pd D d X.1) (pd D d Y.1) D := fun d p hp => Inv216.pd_congr h1 d hp
  have p2 : ∀ d, EqOn (pd D d X.2.1) (pd D d Y.2.1) D := fun d p hp => Inv216.pd_congr h2 d hp
  have p3 : ∀ d, EqOn (pd D d X.2.2) (pd D d Y.2.2) D := fun d p hp => Inv216.pd_congr h3 d hp
  have pp1 : ∀ d e, EqOn (pd D d (pd D e X.1)) (pd D d (pd D e Y.1)) D :=
    fun d e p hp => Inv216.pd_congr (p1 e) d hp
  have ppp1 : ∀ d e f, EqOn (pd D d (pd D e (pd D f X.1))) (pd D d (pd D e (pd D f Y.1))) D :=
    fun d e f p hp => Inv216.pd_congr (pp1 e f) d hp
  have pp2 : ∀ d e, EqOn (pd D d (pd D e X.2.1)) (pd D d (pd D e Y.2.1)) D :=
    fun d e p hp => Inv216.pd_congr (p2 e) d hp
  have pp3 : ∀ d e, EqOn (pd D d (pd D e X.2.2)) (pd D d (pd D e Y.2.2)) D :=
    fun d e p hp => Inv216.pd_congr (p3 e) d hp
  obtain ⟨⟨c1, c2, c3⟩, hG, hB⟩ := hX
  refine ⟨⟨c1.congr h1.symm, c2.congr h2.symm, c3.congr h3.symm⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hG t ht
    have hp : ((0 : ℝ), t) ∈ D := ht
    have u1 : partialU D X.1 (0, t) = partialU D Y.1 (0, t) := p1 true hp
    have u11 : partialU D (partialU D X.1) (0, t) = partialU D (partialU D Y.1) (0, t) := pp1 true true hp
    have u111 : partialU D (partialU D (partialU D X.1)) (0, t) =
        partialU D (partialU D (partialU D Y.1)) (0, t) := ppp1 true true true hp
    have w1 : partialU D X.2.1 (0, t) = partialU D Y.2.1 (0, t) := p2 true hp
    have w11 : partialU D (partialU D X.2.1) (0, t) = partialU D (partialU D Y.2.1) (0, t) :=
      pp2 true true hp
    have s1 : partialU D X.2.2 (0, t) = partialU D Y.2.2 (0, t) := p3 true hp
    have s11 : partialU D (partialU D X.2.2) (0, t) = partialU D (partialU D Y.2.2) (0, t) :=
      pp3 true true hp
    refine ⟨(h1 hp).symm.trans g1, u1.symm.trans g2, u11.symm.trans g3, u111.symm.trans g4,
      (h2 hp).symm.trans g5, w1.symm.trans g6, w11.symm.trans g7, (h3 hp).symm.trans g8,
      s1.symm.trans g9, s11.symm.trans g10⟩
  · obtain ⟨b1, b2, b3⟩ := hB
    refine ⟨fun p hp d e f => ?_, fun p hp d e => ?_, fun p hp d e => ?_⟩
    · rw [← ppp1 d e f hp]; exact b1 p hp d e f
    · rw [← pp2 d e hp]; exact b2 p hp d e
    · rw [← pp3 d e hp]; exact b3 p hp d e

/-- Real-number core of the `k_K` bound: `exp 1 ≤ 3`. -/
theorem exp_half_le_three {x : ℝ} (hx : |x| ≤ 1) : Real.exp |x| ≤ 3 := by
  have h1 : Real.exp |x| ≤ Real.exp 1 := Real.exp_le_exp.2 hx
  linarith [Real.exp_one_lt_d9]

/-- Graph node GT-CT-MAIN#contraction (step 4' item 1): on the
GT-CT-14 ball `𝔅(M)` with `4 ≤ M`, `Mδ ≤ 1` and `‖F‖_{C²} ≤ K`, the lower-order size
carrier `κ(X,Δ_J) ≤ max(4,|Λ|,K+1)` holds. -/
theorem kappa_of_ball {Λ δ M K : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hM4 : 4 ≤ M) (hMδ : M * δ ≤ 1)
    (hFK : fC2Norm 0 δ F ≤ K) (hFc : ContDiffOn ℝ 2 F (Icc 0 (0 + δ))) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ 0 δ F M) :
    LowerOrderSizeBound Λ (max 4 (max |Λ| (K + 1))) (deltaJ 0 δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R 0 δ X.1) := by
  set C := max 4 (max |Λ| (K + 1)) with hC
  have hC4 : 4 ≤ C := le_max_left _ _
  have hCΛ : |Λ| ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : K + 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hM0 : 0 < M := by linarith
  have hδ4 : δ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]; nlinarith
  have hMδ2 : M * δ ^ 2 ≤ 2 := by nlinarith
  have hu := uniqueDiffOn_deltaJ 0 hδ
  have hρ : ∀ q ∈ deltaJ 0 δ, q.1 ≤ δ := fun q hq => by linarith [hq.2.1, hq.2.2]
  have hMρ : ∀ q ∈ deltaJ 0 δ, M * q.1 ≤ 1 := fun q hq => by
    have := mul_le_mul_of_nonneg_left (hρ q hq) hM0.le
    linarith
  have hω : ∀ q ∈ deltaJ 0 δ, |X.2.1 q| ≤ 1 := by
    intro q hq
    have h := ball_lapse_abs hδ hX hq
    have h2 : M * (δ / 2) * q.1 ≤ 1 := by
      have a := mul_le_mul_of_nonneg_left (hρ q hq) (by positivity : 0 ≤ M * (δ / 2))
      nlinarith [hq.1]
    exact h.trans h2
  have hRc : ContDiffOn ℝ 2 (loc4R 0 δ X.1) (deltaJ 0 δ) := (loc4Prod_R 0 hδ 2 hX.1.1).1
  have hfun : (fun z => Real.log (Real.exp (X.2.1 z))) = X.2.1 := by
    funext z; exact Real.log_exp _
  refine ⟨by linarith, hCΛ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [Real.log_exp]
    exact (hω q hq).trans (by linarith)
  · intro q hq
    simp only [Real.log_exp]
    exact (exp_half_le_three (hω q hq)).trans (by linarith)
  · intro j q hq
    have h := ball_radius_pd hδ hX j hq
    have : M * δ ^ 2 / 4 ≤ 1 := by nlinarith
    linarith
  · intro j₁ j₂ q hq
    exact (ball_radius_pd2 hδ hX j₁ j₂ hq).trans ((hMρ q hq).trans (by linarith))
  · intro j q hq
    rw [hfun]
    exact (ball_lapse_pd hδ hX j hq).trans ((hMρ q hq).trans (by linarith))
  · intro j q hq
    have h := ball_scalar_pd hδ hFc hX j hq
    have := hρ q hq
    linarith
  · intro q hq
    exact (ball_R_inv_abs hδ hMδ2 hX hq).trans (by linarith)
  · intro j q hq
    have hpos : loc4R 0 δ X.1 q ≠ 0 := by
      have := ball_R_ge_half hδ hMδ2 hX hq
      linarith
    rw [GtCt14.pd_inv hu (hRc.differentiableOn two_ne_zero) j hq hpos]
    have h1 := ball_R_inv_abs hδ hMδ2 hX hq
    have h2 := ball_R_pd hδ hX j hq
    have h3 := hMρ q hq
    rw [abs_mul, abs_mul, abs_neg]
    have h0 : 0 ≤ |pd (deltaJ 0 δ) j (loc4R 0 δ X.1) q| := abs_nonneg _
    have h4 : |pd (deltaJ 0 δ) j (loc4R 0 δ X.1) q| ≤ 1 := h2.trans h3
    have h5 : 0 ≤ |(loc4R 0 δ X.1 q)⁻¹| := abs_nonneg _
    calc |(loc4R 0 δ X.1 q)⁻¹| * |(loc4R 0 δ X.1 q)⁻¹| *
          |pd (deltaJ 0 δ) j (loc4R 0 δ X.1) q| ≤ 2 * 2 * 1 := by gcongr
      _ ≤ C := by linarith

end CriticalCollapse.Ctr220
