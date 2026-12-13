module

public import CriticalCollapse.Proofs.Znorm186.All
public import CriticalCollapse.Proofs.ReadyD179.Words
public import CriticalCollapse.Proofs.Loc4Ball156.Main
public import CriticalCollapse.Proofs.Loc4D2.NormBridge

@[expose] public section
namespace CriticalCollapse.Znorm195
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b Flat Abel GtCt14
open Loc4Tame157 Znorm186 _root_.CriticalCollapse.Inv

/-- Graph node CTX-MT2: an exact-order coordinate
seminorm is bounded by any common bound of all ordered words of that length. -/
theorem orderNorm_le_of_words {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) {n : ℕ}
    {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : ContDiffOn ℝ n f D) (hC : 0 ≤ C)
    (h : ∀ w : List Bool, w.length = n → ∀ p ∈ D, |flatWordDerivative D w f p| ≤ C) :
    fieldOrderNorm n D f ≤ C :=
  Loc4D2.fieldOrderNorm_le_of_pointwise n D f C hC (fun d p hp => by
    rw [C3Ab3Full.fieldPartial_eq_word hD hf n le_rfl d p hp]
    exact h _ (by simp [C3Ab3Full.fieldWord]) p hp)

/-- Graph node CTX-MT2 (proof step 2): the
pre-absorption sup estimate of the actual solution,
`T ≤ ‖F″‖ + 8k⁴ + δ(10k³T + 14k⁵)`, where `T = |r|₃+|ω|₂+|φ|₂` and
`‖F″‖ = |F|₂` is the sup of `F″` on `J`. -/
theorem ctxMt2_topSup_pre {Λ t₀ δ k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    topTripleNorm 2 (deltaJ t₀ δ) X ≤ (flatIntervalOrderSemi t₀ δ 2 F).toReal + 8*k^4 +
      δ*(10*k^3*topTripleNorm 2 (deltaJ t₀ δ) X+14*k^5) := by
  let D := deltaJ t₀ δ
  let T := topTripleNorm 2 D X
  let κ := (flatIntervalOrderSemi t₀ δ 2 F).toReal
  let N := scalarSource t₀ δ X
  let B := 2*k^3+2*k^2*T
  have hk : 1 ≤ k := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hT0 : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨rRep, wRep, φRep⟩ := ctxRepr hδ hX
  change EqOn X.2.2 (fun p => centreA F p + sideS N p) D at φRep
  -- radius: |r|₃ ≤ 4k⁴ + δ/2 (2k³T+8k⁵)
  have hHr : ContDiffOn ℝ 2 (radiusSource Λ X) D :=
    (contDiffOn_const.mul hX.2.1.exp).mul (hX.1.of_le (by norm_num))
  have hHr0 : ∀ t, ((0 : ℝ), t) ∈ D → radiusSource Λ X (0, t) = 0 := by
    intro t ht
    have hc := (hX.2.2.2.2.2.2.2 (0, t) ⟨ht, rfl⟩).1
    simp [radiusSource, hc]
  have hr1 := ctxL1_radiusSource_first hδ hδ1 hX hκ
  have hr2 := ctxMt2_radiusSource_second_abs hδ hδ1 hX hκ
  have hjr := sideD_jetBound_three hδ (by linarith) (by positivity : 0 ≤ 2*k^3*T+8*k^5) hHr hHr0
    (fun p hp => ⟨hr1 true p hp, hr1 false p hp⟩) (fun p hp => hr2 false false p hp)
  have hDr : ContDiffOn ℝ 1 (sideD (radiusSource Λ X)) D :=
    ((gtCtD1_kge1 t₀ hδ 1 (by exact_mod_cast hHr)).1).of_le (by norm_num)
  have hrN : fieldOrderNorm 3 D X.1 ≤ 4*k^4 + δ/2*(2*k^3*T+8*k^5) := by
    apply orderNorm_le_of_words (n := 3) hu (by exact_mod_cast hX.1) (by positivity)
    intro w hw p hp
    obtain ⟨b₁, b₂, b₃, rfl⟩ : ∃ b₁ b₂ b₃ : Bool, w = [b₁, b₂, b₃] := by
      match w, hw with
      | [b₁, b₂, b₃], _ => exact ⟨b₁, b₂, b₃, rfl⟩
    have hs : flatWordDerivative (deltaJ t₀ δ) [b₁, b₂, b₃]
        (fun p => p.1 + sideD (radiusSource Λ X) p) p =
        flatWordDerivative (deltaJ t₀ δ) [b₁, b₂, b₃] (sideD (radiusSource Λ X)) p :=
      shift_word_three hδ hDr b₁ b₂ b₃ hp
    rw [flatWord_congr rRep _ hp, hs]
    exact jetDist_flatWord_le hjr _ (by simp) p hp
  -- lapse: |ω|₂ ≤ 4k² + δ/2 (4kT+2k³)
  have hW : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D := by
    have hφv : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hX.2.2.1
    have hφu : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD (e := (1,0)) hu hX.2.2.1
    exact ((hφv.pow 2).sub (hφu.pow 2)).add (contDiffOn_const.mul (hX.2.1.of_le (by norm_num)).exp)
  have hw1 := ctxMt2_lapseSource_first_abs hδ hX hκ
  have hjw := sideD_jetBound_two hδ (by linarith) (by positivity : 0 ≤ 4*k*T+2*k^3) hW
    (ctxL1_lapseSource_sup hκ) (fun p hp => ⟨hw1 true p hp, hw1 false p hp⟩)
  have hwN : fieldOrderNorm 2 D X.2.1 ≤ 4*k^2 + δ/2*(4*k*T+2*k^3) := by
    apply orderNorm_le_of_words (n := 2) hu (by exact_mod_cast hX.2.1) (by positivity)
    intro w hw p hp
    rw [flatWord_congr wRep _ hp]
    exact jetDist_flatWord_le hjw _ (by omega) p hp
  -- scalar: |φ|₂ ≤ ‖F″‖ + 2Bδ
  have hN := (ctxRepr_scalarEquation hδ hX).1
  have habs := ctxMt2_scalarSource_first_abs hδ hX hκ
  have hlinear : ∀ p ∈ D, |N p| ≤ B*p.1 := by
    intro p hp
    exact radial_bound hδ hN (gtCt14Uniqueness_sourceCentre hδ hX) (habs true) hp
  have hc0 : ∀ g : ℝ × ℝ → ℝ, (∀ p ∈ D, |g p| ≤ B) → SideS.sideC0Norm t₀ δ g ≤ B := by
    intro g hg
    apply csSup_le
    · exact ⟨|g (0,t₀)|, (0,t₀), by exact ⟨le_rfl,by linarith,by simp,by linarith⟩, rfl⟩
    · rintro y ⟨p,hp,rfl⟩
      exact hg p hp
  have hC1 : DsS3.sideC1Norm t₀ δ N ≤ B := by
    apply max_le
    · apply hc0 N
      intro p hp
      exact (hlinear p hp).trans (by nlinarith [hp.2.1])
    · exact max_le (hc0 _ (habs true)) (hc0 _ (habs false))
  have hjs := sideS_jetBound_two hδ (by linarith : δ ≤ 2) hB0 hB0 hN hlinear hC1
  have hS2 : ContDiffOn ℝ 2 (sideS N) D := SideS3.gtCtS0_C2 hδ hN
  have hA2 : ContDiffOn ℝ 2 (centreA F) D := (centreA_props hδ hF).1
  have hφN : fieldOrderNorm 2 D X.2.2 ≤ κ + (2*B+2*B)*(δ/2) := by
    apply orderNorm_le_of_words (n := 2) hu (by exact_mod_cast hX.2.2.1) (by positivity)
    intro w hw p hp
    rw [flatWord_congr φRep _ hp, flatWord_add hu w (by rw [hw]; exact hA2) (by rw [hw]; exact hS2) hp]
    have h1 := Loc4Ball156.centreA_word_le_semi hδ hF w (by omega) hp
    rw [hw] at h1
    have h2 := jetDist_flatWord_le hjs w (by omega) p hp
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsum : T = fieldOrderNorm 3 D X.1 + fieldOrderNorm 2 D X.2.1 + fieldOrderNorm 2 D X.2.2 := rfl
  change T ≤ κ + 8*k^4 + δ*(10*k^3*T+14*k^5)
  have hk2 : k^2 ≤ k^4 := pow_le_pow_right₀ hk (by norm_num)
  have hk1 : k ≤ k^3 := by
    have := pow_le_pow_right₀ hk (show 1 ≤ 3 by norm_num); simpa using this
  have hk23 : k^2 ≤ k^3 := pow_le_pow_right₀ hk (by norm_num)
  have hk35 : k^3 ≤ k^5 := pow_le_pow_right₀ hk (by norm_num)
  have hδ0 := hδ.le
  have e1 := mul_le_mul_of_nonneg_left hk1 (mul_nonneg hδ0 hT0)
  have e2 := mul_le_mul_of_nonneg_left hk23 (mul_nonneg hδ0 hT0)
  have e3 := mul_le_mul_of_nonneg_left hk35 hδ0
  dsimp [B] at hφN
  nlinarith [hrN, hwN, hφN]

/-- Graph node CTX-MT2: with `28k³δ ≤ 1`, the
actual top sup norm satisfies `T ≤ 2‖F″‖ + 30k⁵`. -/
theorem ctxMt2_topSup {Λ t₀ δ k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsmall : 28*k^3*δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    topTripleNorm 2 (deltaJ t₀ δ) X ≤ 2*(flatIntervalOrderSemi t₀ δ 2 F).toReal + 30*k^5 :=
  ctxMt2_sup_absorb hκ.1 ENNReal.toReal_nonneg (topTripleNorm_nonneg _ _ _) hδ.le hsmall
    (ctxMt2_topSup_pre hδ hδ1 hF hX hκ)

end CriticalCollapse.Znorm195
