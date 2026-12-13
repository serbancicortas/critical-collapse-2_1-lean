module

public import CriticalCollapse.Proofs.ExtOwnerC.HigherPureComplete
public import CriticalCollapse.Proofs.C3Fwd.UniformNormalRates

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- P53G-CONV, clause C4: uniform normal and first-mixed Cauchy rates for
actual family members on their entire common rectangle. The coefficient
and thresholds precede the two auxiliary parameters and the domain. -/
theorem exteriorDifference_uniformNormalRates
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ C U Vstar : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a δ ε T : ℝ, 0 < δ → δ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let I := Icc a (-ε)
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let L := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    let R := fun p => F.radius δ p-F.radius ε p
    ∀ p ∈ D,
      (∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        |((partialV D)^[j] Φ) p|+|((partialV D)^[j] L) p|+
          |((partialV D)^[m] R) p| ≤ C*ε^χ) ∧
      (∀ j : ℕ, j+1 ≤ k → |Cm232.mixedV I D j Φ p| ≤ C*ε^χ*|p.1|^(η₄-1)) := by
  obtain ⟨C_PRE,Cd,Ub,Vb,hPRE,_hCd,hUb,hUb1,hVb,hVb1,hboot⟩ :=
    exteriorDifference_bootstrap n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄ hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨Cdu,Cdv,Uq,Vq,hCdu,hCdv,hUq,_hUq1,hVq,_hVq1,hpoint⟩ :=
    exteriorDifference_pointwise n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄ hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨Ch,Uh,Vh,hCh,hUh,_hUh1,hVh,_hVh1,hhigh⟩ :=
    exteriorDifference_higherPure n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄ hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  let M := 1+C_PRE+Cdu+Cdv+Ch
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hPRE,hCdu,hCdv,hCh]
  have hPM : C_PRE ≤ M := by dsimp [M]; linarith only [hPRE,hCdu,hCdv,hCh]
  have hduM : Cdu ≤ M := by dsimp [M]; linarith only [hPRE,hCdu,hCdv,hCh]
  have hdvM : Cdv ≤ M := by dsimp [M]; linarith only [hPRE,hCdu,hCdv,hCh]
  have hHM : Ch ≤ M := by dsimp [M]; linarith only [hPRE,hCdu,hCdv,hCh]
  have hM3 : M ≤ 3*M := by linarith only [hM]
  refine ⟨3*M,min Ub (min Uq Uh),min Vb (min Vq Vh),by positivity,
    lt_min hUb (lt_min hUq hUh),(min_le_left _ _).trans hUb1,
    lt_min hVb (lt_min hVq hVh),(min_le_left _ _).trans hVb1,?_⟩
  intro a δ ε T hδ hδε hεin haU hT hTV B F
  dsimp only
  have haUb : |a| ≤ Ub := haU.trans (min_le_left _ _)
  have hTVb : T ≤ Vb := hTV.trans (min_le_left _ _)
  have hb := (hboot a δ ε T hδ hδε hεin haUb hT hTVb B F).2.1
  have hpw := hpoint a δ ε T hδ hδε hεin
    (haU.trans ((min_le_right _ _).trans (min_le_left _ _))) hT
    (hTV.trans ((min_le_right _ _).trans (min_le_left _ _))) B F
  have hh := hhigh a δ ε T hδ hδε hεin
    (haU.trans ((min_le_right _ _).trans (min_le_right _ _))) hT
    (hTV.trans ((min_le_right _ _).trans (min_le_right _ _))) B F
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let I := Icc a (-ε)
  let w := Elem.b0c n^2+1
  let Φ := fun p => F.scalar δ p-F.scalar ε p
  let L := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
  let R := fun p => F.radius δ p-F.radius ε p
  let O := fun p => F.lapse δ p-F.lapse ε p
  let FF := Cm232.differenceForcing D (F.radius δ) (F.radius ε) (F.scalar ε)
  let Isrc := fun p => (∑ j ∈ Finset.range k, (Nat.choose (k-1) j:ℝ)*
    (Cm232.mixedV I D j (F.scalar δ) p*((partialV D)^[k-j] Φ) p+
      Cm232.mixedV I D j Φ p*((partialV D)^[k-j] (F.scalar ε)) p))-
        (Λ/2)*((partialV D)^[k-1] O) p
  have hε : 0 < ε := hδ.trans hδε
  have ha : a < -ε := by linarith only [hεin]
  have ha1 : |a| ≤ 1 := (haUb.trans hUb1).trans (by norm_num : (1/2:ℝ) ≤ 1)
  have hT1 : T ≤ 1 := hTVb.trans hVb1
  have hw : 1 ≤ w := by dsimp [w]; linarith only [sq_nonneg (Elem.b0c n)]
  have hη₁ : 0 < η₁ := hη₃.trans hη₃₁
  have hχw : χ ≤ w := by dsimp [w]; linarith only [hη₄,hη₂₄,hη₁₂,hη₁]
  have hsε := F.solution ε hε hεin
  have hsδ := F.solution δ hδ (hδε.trans hεin)
  have hsub : D ⊆ exteriorAux a δ T := prod_mono (Icc_subset_Icc le_rfl (by linarith only [hδε])) Subset.rfl
  have hreg : ContDiffOn ℝ k Φ D := (hsδ.2.2.2.2.1.mono hsub).sub hsε.2.2.2.2.1
  intro p hp
  have hV0 : 0 ≤ p.2 := hp.2.1
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hε)).ne
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hε))]
    have haa := ha1
    rw [abs_of_neg (ha.trans (neg_neg_of_pos hε))] at haa
    linarith only [hp.1.1,haa]
  have grow {z c d v : ℝ} (hz : |z| ≤ c*v) (hc : c ≤ d) (hv : 0 ≤ v) : |z| ≤ d*v :=
    hz.trans (mul_le_mul_of_nonneg_right hc hv)
  have hRates := C3Fwd.p53gConv_uniform_normal_rates (D := D) (I := I) (R := R) (L := L)
    (Φ := Φ) (O := O) (Hsrc := FF) (Isrc := Isrc) hk hM hε hx hx1 hp.2.1 (hp.2.2.trans hT1)
    hw hχw hη₁.le (hη₁.le.trans hη₁₂.le) (hη₁.le.trans (hη₁₂.trans hη₂₄).le)
    (by intro i hi; exact ⟨(hb p.1 hp.1 p.2 hp.2 i (by omega)).1,(hb p.1 hp.1 p.2 hp.2 i (by omega)).2.1⟩)
    (by
      intro i hi
      have hi' := hb p.1 hp.1 p.2 hp.2 i (by omega)
      exact ⟨hi'.2.2.2.2.1.trans (by gcongr),hi'.2.2.2.2.2.1.trans (by gcongr),
        hi'.2.2.2.2.2.2.1.trans (by gcongr),hi'.2.2.2.2.2.2.2.trans (by gcongr)⟩)
    ((hpw.2.2 p hp).2.2.trans (by gcongr))
    ⟨(hh p hp).1.trans (by gcongr),(hh p hp).2.1.trans (by gcongr),(hh p hp).2.2.trans (by gcongr)⟩
    (by
      intro i hi
      have hcoeff := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hε.le χ))
          (Real.rpow_nonneg hV0 (3/2:ℝ))) (Real.rpow_nonneg (abs_nonneg p.1) ((i:ℝ)*w+η₄))
      exact (hpw.1 p.1 hp.1 p.2 hp.2 i (by omega)).trans (by simpa only [one_mul] using hcoeff))
    (by
      intro i hi
      dsimp only [I,D]
      rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hsε.2.1
        (hreg.of_le (by exact_mod_cast (by omega : i+1 ≤ k))) hp]
      exact (hpw.2.1 p.1 hp.1 p.2 hp.2 i (by omega)).trans (by gcongr))
  exact ⟨fun j m hj hm => hRates.1 j hj m hm,fun j hj =>
    (hRates.2 j (by omega)).trans (by gcongr)⟩

end CriticalCollapse.ExtOwnerC
