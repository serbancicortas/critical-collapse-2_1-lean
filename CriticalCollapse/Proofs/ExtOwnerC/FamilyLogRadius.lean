module

public import CriticalCollapse.Proofs.ExtOwnerC.FamilyPsi

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Source Lemma LR and PA (P52-GAPS L39–73): all logarithmic
radius coefficients and the positive radius collar for the actual family.
The complete auxiliary closure and preliminary estimates are instantiated
internally. One coefficient and both thresholds precede the domains. -/
theorem exteriorAuxiliaryFamily_logRadiusBounds
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ L U Vstar : ℝ, 0 < L ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a ε T : ℝ, 0 < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    (∀ p ∈ D, |p.1|/4 ≤ F.radius ε p ∧ F.radius ε p ≤ |p.1|) ∧
    (∀ p ∈ D,
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] (fun q => Real.log (F.radius ε q))) p| ≤
        L*|p.1|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun q => Real.log (F.radius ε q))) p| ≤ L*|p.1|^((j:ℝ)*w))) := by
  let w := Elem.b0c n^2+1
  have hw : 1 ≤ w := by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)]
  obtain ⟨A,Up,hA,hUp,_hUp1,hpre⟩ := exteriorAuxiliaryFamily_preliminary_of_bootstrap
    n k hn hk Λ κ C_H hΛ hκ hCH
  let R := A+C_H+1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hAR : A ≤ R := by dsimp [R]; linarith
  have hAHR : A+C_H ≤ R := by dsimp [R]; linarith
  obtain ⟨L,hL,hlog⟩ := ExtOwnerA.radius_log_coefficients_of_bounds k R hR
  obtain ⟨Cw,_hCw,hclosure⟩ := exteriorAuxiliaryFamily_bootstrapClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  let δ₁ := 1+Elem.b0c n^2/3
  let δ₂ := 1+2*Elem.b0c n^2/3
  obtain ⟨Uc,Vstar,hUc,hUc1,hV,hV1,hclosed⟩ := hclosure δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  refine ⟨L,min Uc Up,Vstar,hL,lt_min hUc hUp,(min_le_left _ _).trans hUc1,hV,hV1,?_⟩
  intro a ε T hε hεin haU hT hTV B F
  dsimp only
  have ha : a < -ε := by linarith
  have hT1 : T ≤ 1 := hTV.trans hV1
  have ha1 : |a| ≤ 1 := (haU.trans ((min_le_left _ _).trans hUc1)).trans (by norm_num)
  let D := exteriorAux a ε T
  have hs := F.solution ε hε hεin
  have hclosure' := hclosed a ε T hε hεin (haU.trans (min_le_left _ _)) hT hTV B F
  have hp := hpre a ε T Cw δ₁ δ₂ hε hεin (haU.trans (min_le_right _ _)) hT hT1
    hδ₁ hδ₁₂ hδ₂ B F hclosure'
  have hI : Icc a (-ε) ⊆ Ico a 0 := fun u hu => ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
  have hrange : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |u|/4 ≤ F.radius ε (u,V) ∧ F.radius ε (u,V) ≤ |u| := by
    intro u hu V hV
    exact ⟨(hp (u,V) ⟨hu,hV⟩).2.2.1,(hp (u,V) ⟨hu,hV⟩).2.2.2.1⟩
  have hn : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] (F.radius ε)) (u,V)| ≤ R*|u|^((j:ℝ)*w+1) := by
    intro u hu V hV j hj hjk
    have hh := ((hp (u,V) ⟨hu,hV⟩).2.2.2.2.1 (j-1) (by omega)).1
    have he : j-1+1 = j := by omega
    have he' : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast he
    rw [he,he'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hAR (by positivity))
  have hm : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |partialU D ((partialV D)^[j] (F.radius ε)) (u,V)| ≤ R*|u|^((j:ℝ)*w) := by
    intro u hu V hV j hj
    have hh := (hp (u,V) ⟨hu,hV⟩).2.2.2.2.2.2.2.2.1 j (by omega)
    have hin := B.h9 u (hI hu) j (by omega)
    rw [mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico a 0) j
      (B.solution.2.2.2.1.of_le (by exact_mod_cast (by omega : j+1 ≤ k+1))) (hI hu) B.cone] at hin
    have hx : |u| ≤ 1 := by
      rw [abs_of_neg (hu.2.trans_lt (neg_neg_of_pos hε)),abs_of_neg (ha.trans (neg_neg_of_pos hε))] at *
      linarith [hu.1]
    have hpow : |u|^(((j:ℝ)+1)*w) ≤ |u|^((j:ℝ)*w) :=
      Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hu.2.trans_lt (neg_neg_of_pos hε)).ne) hx (by linarith)
    have htri := abs_add_le (partialU D ((partialV D)^[j] (F.radius ε)) (u,V)-
      partialU B.domain ((partialV B.domain)^[j] B.radius) (u,0))
      (partialU B.domain ((partialV B.domain)^[j] B.radius) (u,0))
    rw [sub_add_cancel] at htri
    have hinc : A*V*|u|^(((j:ℝ)+1)*w) ≤ A*|u|^((j:ℝ)*w) :=
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hA.le hV.1)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right (hV.2.trans hT1) (show 0 ≤ A*|u|^((j:ℝ)*w) by positivity)])
    exact (htri.trans (add_le_add hh hin)).trans (by
      have hh' := mul_le_mul_of_nonneg_right hAHR (show 0 ≤ |u|^((j:ℝ)*w) by positivity)
      linarith)
  have hlogs := hlog a (-ε) T w (F.radius ε) ha (neg_neg_of_pos hε) hT hs.2.2.2.1 hrange hn hm
  exact ⟨fun p hp => hrange p.1 hp.1 p.2 hp.2,
    fun p hp => ⟨(hlogs p.1 hp.1 p.2 hp.2).2,(hlogs p.1 hp.1 p.2 hp.2).1⟩⟩

/-- Source Lemma LR on the common difference rectangle (P52-GAPS
L184–204): restriction preserves every normal and mixed logarithmic
coefficient, with the same uniform constant. No extra regularity or
auxiliary estimate is an input. -/
theorem exteriorAuxiliaryFamily_commonLogRadiusBounds
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ L U Vstar : ℝ, 0 < L ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a σ ε T : ℝ, 0 < σ → σ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    (∀ p ∈ D, |p.1|/4 ≤ F.radius σ p ∧ F.radius σ p ≤ |p.1|) ∧
    (∀ p ∈ D,
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] (fun q => Real.log (F.radius σ q))) p| ≤
        L*|p.1|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun q => Real.log (F.radius σ q))) p| ≤ L*|p.1|^((j:ℝ)*w))) := by
  obtain ⟨L,U,Vstar,hL,hU,hU1,hV,hV1,hlogs⟩ :=
    exteriorAuxiliaryFamily_logRadiusBounds n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨L,U,Vstar,hL,hU,hU1,hV,hV1,?_⟩
  intro a σ ε T hσ hσε hεin haU hT hTV B F
  dsimp only
  let D := exteriorAux a ε T
  let DA := exteriorAux a σ T
  have hε : 0 < ε := hσ.trans hσε
  have ha : a < -ε := by linarith
  have hsub : D ⊆ DA := fun p hp => ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hs := F.solution σ hσ (hσε.trans hεin)
  have hD := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hT)
  have hr := F.radius_pos σ hσ (hσε.trans hεin)
  have hreg := hs.2.2.2.1.log (fun p hp => (hr p hp).ne')
  have hlog := hlogs a σ T hσ (hσε.trans hεin) haU hT hTV B F
  refine ⟨fun p hp => hlog.1 p (hsub hp),?_⟩
  intro p hp
  constructor
  · intro j hj
    rw [mixed_subset hsub hD hs.2.1 j
      (hreg.of_le (by exact_mod_cast (by omega : j+1 ≤ k+1))) hp]
    exact (hlog.2 p (hsub hp)).1 j hj
  · intro j hj hjk
    rw [normal_subset hsub hD hs.2.1 j (hreg.of_le (by exact_mod_cast (hjk.trans (Nat.le_succ k)))) hp]
    exact (hlog.2 p (hsub hp)).2 j hj hjk

end CriticalCollapse.ExtOwnerC
