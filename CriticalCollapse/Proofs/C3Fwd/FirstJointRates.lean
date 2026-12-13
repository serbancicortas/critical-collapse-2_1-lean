module

public import CriticalCollapse.Proofs.C3Fwd.FirstLapseJets
public import CriticalCollapse.Proofs.C3Fwd.ActualNormalLimit

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289

/-- Graph node P53G-CONV, first total-order Cauchy step
(P52-GAPS L249–266): all three actual fields have a common power rate
for their values and joint first Frechet jets on every closed compact
rectangle. The log-lapse u rate is obtained from its integrated equation;
the scalar and radius rates use the proved difference estimates. -/
theorem p53gConv_actual_first_jets_cauchy
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ ε₀ > 0, ∃ C > 0,
    ∀ a T : ℝ, ε₀ < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
    let K := exteriorAux a ε₀ T
    ∀ j ≤ 1, ∀ p ∈ K,
      ‖iteratedFDerivWithin ℝ j (F.scalar δ) K p-iteratedFDerivWithin ℝ j (F.scalar ε) K p‖+
      ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse δ q)) K p-
        iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖+
      ‖iteratedFDerivWithin ℝ j (F.radius δ) K p-iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ C*ε^χ := by
  obtain ⟨Ul,Vl,hUl,hUl1,hVl,hVl1,hlog⟩ :=
    p53gConv_logFirstJets_cauchy n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨N,Un,Vn,hN,hUn,_hUn1,hVn,_hVn1,hrate⟩ :=
    ExtOwnerC.exteriorDifference_uniformNormalRates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨P,_Cd,Ub,Vb,hP,_hCd,hUb,_hUb1,hVb,_hVb1,hboot⟩ :=
    ExtOwnerC.exteriorDifference_bootstrap n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Ul (min Un Ub),min Vl (min Vn Vb),lt_min hUl (lt_min hUn hUb),
    (min_le_left _ _).trans hUl1,lt_min hVl (lt_min hVn hVb),(min_le_left _ _).trans hVl1,?_⟩
  intro ε₀ hε₀
  obtain ⟨Cl,hCl,hcl⟩ := hlog ε₀ hε₀
  let Z := max 1 ε₀⁻¹
  let C := Cl+4*N+P+N*Z+1
  have hZ : 1 ≤ Z := le_max_left _ _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a T hε₀in haU hT hTV B F δ ε hδ hδε hεε₀ K j hj p hp
  have hε : 0 < ε := hδ.trans hδε
  have hεin : ε < -a := hεε₀.trans_lt hε₀in
  have hδin : δ < -a := hδε.trans hεin
  have ha : a < -ε := by linarith only [hεin]
  have ha₀ : a < -ε₀ := by linarith only [hε₀in]
  let D := exteriorAux a ε T
  let Φ := fun q => F.scalar δ q-F.scalar ε q
  let R := fun q => F.radius δ q-F.radius ε q
  have hKD : K ⊆ D := prod_mono (Icc_subset_Icc le_rfl (by linarith only [hεε₀])) Subset.rfl
  have hDδ : D ⊆ exteriorAux a δ T := prod_mono (Icc_subset_Icc le_rfl (by linarith only [hδε])) Subset.rfl
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc ha₀).prod (uniqueDiffOn_Icc hT)
  have hsε := F.solution ε hε hεin
  have hsδ := F.solution δ hδ hδin
  have hΦ : ContDiffOn ℝ k Φ D := (hsδ.2.2.2.2.1.mono hDδ).sub hsε.2.2.2.2.1
  have hR : ContDiffOn ℝ (k+1:ℕ) R D := (hsδ.2.2.2.1.mono hDδ).sub hsε.2.2.2.1
  have hpD := hKD hp
  have hnrm := hrate a δ ε T hδ hδε hεin
    (haU.trans ((min_le_right _ _).trans (min_le_left _ _))) hT
    (hTV.trans ((min_le_right _ _).trans (min_le_left _ _))) B F p hpD
  have hb := (hboot a δ ε T hδ hδε hεin
    (haU.trans ((min_le_right _ _).trans (min_le_right _ _))) hT
    (hTV.trans ((min_le_right _ _).trans (min_le_right _ _))) B F).2.1
  have hl := hcl a T hε₀in (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) B F δ ε hδ hδε hεε₀ p hp
  have hpow : 0 < ε^χ := Real.rpow_pos_of_pos hε χ
  have hn0 := hnrm.1 0 0 (by omega) (by omega)
  have hn1 := hnrm.1 1 1 (by omega) (by omega)
  simp only [Function.iterate_zero_apply] at hn0
  simp only [Function.iterate_one] at hn1
  change |partialV D Φ p|+|partialV D (fun q => Real.log (F.lapse δ q)-Real.log (F.lapse ε q)) p|+|partialV D R p| ≤ N*ε^χ at hn1
  by_cases hj0 : j=0
  · subst j
    simp only [← dist_eq_norm,dist_iteratedFDerivWithin_zero,Real.dist_eq]
    exact hn0.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith only [hCl,hN,hP,hZ]) hpow.le)
  have hj1 : j=1 := by omega
  subst j
  have hu0 : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hε₀)
  have hx : 0 < |p.1| := abs_pos.mpr hu0.ne
  have ha1 : |a| ≤ 1 := (haU.trans ((min_le_left _ _).trans hUl1)).trans (by norm_num)
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hu0,abs_of_neg (ha₀.trans (neg_neg_of_pos hε₀))] at *
    linarith only [hp.1.1,ha1]
  have hεx : ε₀ ≤ |p.1| := by rw [abs_of_neg hu0]; linarith only [hp.1.2]
  have hxZ : |p.1|⁻¹ ≤ Z := ((inv_le_inv₀ hx hε₀).mpr hεx).trans (le_max_right _ _)
  have hη₄p : 0 < η₄ := hη₃.trans (hη₃₁.trans (hη₁₂.trans hη₂₄))
  have hweight : |p.1|^(η₄-1) ≤ Z :=
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith : (-1:ℝ) ≤ η₄-1)).trans
      (by simpa only [Real.rpow_neg_one] using hxZ)
  have hφu : |partialU K Φ p| ≤ N*Z*ε^χ := by
    change |partialU K ((partialV K)^[0] Φ) p| ≤ N*Z*ε^χ
    rw [mixed_subset hKD hK hsε.2.1 0
      (hΦ.of_le (by exact_mod_cast (show 0+1 ≤ k by omega))) hp]
    have hh := hnrm.2 0 (by omega)
    rw [Cm232.mixedV_eq_partialU (n := 0) (uniqueDiffOn_Icc ha) hsε.2.1
      (hΦ.of_le (by exact_mod_cast (show 0+1 ≤ k by omega))) hpD] at hh
    simp only [Function.iterate_zero_apply] at hh
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hweight (show 0 ≤ N*ε^χ by positivity)])
  have hru : |partialU K R p| ≤ P*ε^χ := by
    change |partialU K ((partialV K)^[0] R) p| ≤ P*ε^χ
    rw [mixed_subset hKD hK hsε.2.1 0
      (hR.of_le (by exact_mod_cast (show 0+1 ≤ k+1 by omega))) hp]
    have hh := (hb p.1 hpD.1 p.2 hpD.2 0 (by omega)).2.2.2.2.2.2.1
    simp only [Nat.cast_zero] at hh
    change |Cm232.mixedV (Icc a (-ε)) D 0 R p| ≤ P*ε^χ*p.2^2*|p.1|^(((0:ℝ)+1)*(Elem.b0c n^2+1)+η₂) at hh
    have hm := Cm232.mixedV_eq_partialU (n := 0) (uniqueDiffOn_Icc ha) hsε.2.1
      (hR.of_le (by exact_mod_cast (show 0+1 ≤ k+1 by omega))) hpD
    change Cm232.mixedV (Icc a (-ε)) D 0 R p=partialU D ((partialV D)^[0] R) p at hm
    rw [hm] at hh
    simp only [Function.iterate_zero_apply,zero_add,one_mul] at hh
    have hη₂ : 0 < η₂ := hη₃.trans (hη₃₁.trans hη₁₂)
    have hw : 0 ≤ Elem.b0c n^2+1+η₂ := by positivity
    have hpw := Real.rpow_le_one hx.le hx1 hw
    have hV1 : p.2 ≤ 1 := hp.2.2.trans (hTV.trans ((min_le_left _ _).trans hVl1))
    calc
      _ ≤ P*ε^χ*p.2^2*|p.1|^(Elem.b0c n^2+1+η₂) := hh
      _ ≤ P*ε^χ*1*1 := by gcongr; nlinarith only [hp.2.1,hV1]
      _ = _ := by ring
  have hv (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f D) : partialV K f p=partialV D f p :=
    normal_subset hKD hK hsε.2.1 1 hf hp
  have hφv : |partialV K Φ p| ≤ N*ε^χ := by
    rw [hv Φ (hΦ.of_le (by exact_mod_cast (show 1 ≤ k by omega)))]
    change |partialV D Φ p| ≤ N*ε^χ
    linarith only [hn1,abs_nonneg (partialV D (fun q => Real.log (F.lapse δ q)-Real.log (F.lapse ε q)) p),abs_nonneg (partialV D R p)]
  have hrv : |partialV K R p| ≤ N*ε^χ := by
    rw [hv R (hR.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega)))]
    linarith only [hn1,abs_nonneg (partialV D Φ p),abs_nonneg (partialV D (fun q => Real.log (F.lapse δ q)-Real.log (F.lapse ε q)) p)]
  have bound (f g : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f K) (hg : ContDiffOn ℝ 1 g K) :
      ‖fderivWithin ℝ f K p-fderivWithin ℝ g K p‖ ≤
      |partialU K (fun q => f q-g q) p|+|partialV K (fun q => f q-g q) p| := by
    have hh := p53gConv_firstDerivative_difference_bound K f g p
    rw [← DoubleNull.partialU_sub (hK p hp) (hf.differentiableOn one_ne_zero p hp) (hg.differentiableOn one_ne_zero p hp),
      ← DoubleNull.partialV_sub (hK p hp) (hf.differentiableOn one_ne_zero p hp) (hg.differentiableOn one_ne_zero p hp)] at hh
    exact hh
  have hφb := bound (F.scalar δ) (F.scalar ε)
    ((hsδ.2.2.2.2.1.mono (hKD.trans hDδ)).of_le (by exact_mod_cast (show 1 ≤ k by omega)))
    ((hsε.2.2.2.2.1.mono hKD).of_le (by exact_mod_cast (show 1 ≤ k by omega)))
  have hrb := bound (F.radius δ) (F.radius ε)
    ((hsδ.2.2.2.1.mono (hKD.trans hDδ)).of_le (by exact_mod_cast (show 1 ≤ k+1 by omega)))
    ((hsε.2.2.2.1.mono hKD).of_le (by exact_mod_cast (show 1 ≤ k+1 by omega)))
  simp only [← dist_eq_norm]
  rw [dist_iteratedFDerivWithin_one _ _ (hK p hp) (hK p hp),
    dist_iteratedFDerivWithin_one _ _ (hK p hp) (hK p hp),
    dist_iteratedFDerivWithin_one _ _ (hK p hp) (hK p hp)]
  simp only [dist_eq_norm]
  change ‖fderivWithin ℝ (F.scalar δ) K p-fderivWithin ℝ (F.scalar ε) K p‖ ≤ |partialU K Φ p|+|partialV K Φ p| at hφb
  change ‖fderivWithin ℝ (F.radius δ) K p-fderivWithin ℝ (F.radius ε) K p‖ ≤ |partialU K R p|+|partialV K R p| at hrb
  dsimp only [C]
  nlinarith only [hφb,hrb,hl.2,hφu,hφv,hru,hrv,hN,hpow]

end CriticalCollapse.C3Fwd
