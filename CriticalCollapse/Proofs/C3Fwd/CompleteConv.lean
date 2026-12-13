module

public import CriticalCollapse.Proofs.C3Fwd.ActualAllJetRates
public import CriticalCollapse.Proofs.C3Fwd.ExteriorJetConsequences

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289 GtCt14

/-- Graph node P53G-CONV, COMPLETE C1–C4 conclusion (P52-GAPS L245–273).
All full Frechet Cauchy bounds and absolute bounds, one classical limit
including squared lapse, every incoming jet, and the uniform normal and
first-mixed rates are supplied internally for the actual source family. -/
theorem p53gConv_complete
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -a → ∃ M : ℝ, 0 < M ∧
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      let K := exteriorAux a ε₀ T
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.lapse δ) K p-iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.radius δ) K p-iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.scalar δ) K p-iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse δ q)) K p-
            iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M*ε^χ)) ∧
    (∃ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior a T) ΩE rE φE ∧
      localCkLimit k a T F.lapse ΩE ∧
      localCkLimit (k+1) a T F.radius rE ∧
      localCkLimit k a T F.scalar φE ∧
      localCkLimit k a T (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ p ∈ exterior a T, |p.1|/4 ≤ rE p) ∧
      (∀ u ∈ Ico a 0,
        ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0) ∧
        (∀ j ≤ k, ((partialV (exterior a T))^[j] φE) (u,0) = ((partialV B.domain)^[j] B.scalar) (u,0)) ∧
        (∀ j ≤ k, ((partialV (exterior a T))^[j] (fun p => Real.log (ΩE p))) (u,0) =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0)) ∧
        (∀ i ≤ k+1, ((partialV (exterior a T))^[i] rE) (u,0) = ((partialV B.domain)^[i] B.radius) (u,0)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -a →
      let D := exteriorAux a ε T
      let Φ := fun p => F.scalar δ p-F.scalar ε p
      let L := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
      let R := fun p => F.radius δ p-F.radius ε p
      ∀ p ∈ D,
        (∀ j m : ℕ, j ≤ k → m ≤ k+1 →
          |((partialV D)^[j] Φ) p|+|((partialV D)^[j] L) p|+
            |((partialV D)^[m] R) p| ≤ C*ε^χ) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |Cm232.mixedV (Icc a (-ε)) D j Φ p| ≤ C*ε^χ*|p.1|^(η₄-1))) := by
  obtain ⟨_N,Ua,Va,_hN,hUa,hUa1,hVa,hVa1,hall⟩ :=
    p53gConv_actual_all_jet_rates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨C₄,Ub,Vb,hC₄,hUb,_hUb1,hVb,_hVb1,hC4⟩ :=
    ExtOwnerC.exteriorDifference_uniformNormalRates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Ua Ub,min Va Vb,lt_min hUa hUb,(min_le_left _ _).trans hUa1,
    lt_min hVa hVb,(min_le_left _ _).trans hVa1,?_⟩
  intro a T ha haU hT hTV B F
  obtain ⟨φE,lE,rE,hs,hrpos,hrates,_hnormal,hmatch⟩ := hall a T ha
    (haU.trans (min_le_left _ _)) hT (hTV.trans (min_le_left _ _)) B F
  have ha1 : |a| ≤ 1 := (haU.trans ((min_le_left _ _).trans hUa1)).trans (by norm_num)
  have hlreg : ContDiffOn ℝ k lE (exterior a T) := by
    simpa only [Real.log_exp] using
      hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hφ := p53gConv_exterior_jet_consequences ha ha1 hT hχ hs.2.2.2.2.1
    (fun ε hε hεa => (F.solution ε hε hεa).2.2.2.2.1)
    (by
      intro ε₀ hε₀
      obtain ⟨C,hC,hc⟩ := hrates ε₀ hε₀
      exact ⟨C,hC,fun ε hε => (hc ε hε).1⟩)
  have hl := p53gConv_exterior_jet_consequences ha ha1 hT hχ hlreg
    (fun ε hε hεa => (F.solution ε hε hεa).2.2.1.log
      (fun p hp => ((F.solution ε hε hεa).2.2.2.2.2.1 p hp).ne'))
    (by
      intro ε₀ hε₀
      obtain ⟨C,hC,hc⟩ := hrates ε₀ hε₀
      exact ⟨C,hC,fun ε hε => (hc ε hε).2.1⟩)
  have hr := p53gConv_exterior_jet_consequences ha ha1 hT hχ hs.2.2.2.1
    (fun ε hε hεa => (F.solution ε hε hεa).2.2.2.1)
    (by
      intro ε₀ hε₀
      obtain ⟨C,hC,hc⟩ := hrates ε₀ hε₀
      exact ⟨C,hC,fun ε hε => (hc ε hε).2.2.1⟩)
  have hΩ := p53gConv_exterior_jet_consequences ha ha1 hT hχ hs.2.2.1
    (fun ε hε hεa => (F.solution ε hε hεa).2.2.1)
    (by
      intro ε₀ hε₀
      obtain ⟨C,hC,hc⟩ := hrates ε₀ hε₀
      exact ⟨C,hC,fun ε hε => (hc ε hε).2.2.2⟩)
  refine ⟨?_,?_,⟨C₄,hC₄,?_⟩⟩
  · intro ε₀ hε₀ hε₀a
    obtain ⟨Mφ,hMφ,hφb,hφc⟩ := hφ.1 ε₀ hε₀ hε₀a
    obtain ⟨Ml,hMl,hlb,hlc⟩ := hl.1 ε₀ hε₀ hε₀a
    obtain ⟨Mr,hMr,hrb,hrc⟩ := hr.1 ε₀ hε₀ hε₀a
    obtain ⟨MΩ,hMΩ,hΩb,hΩc⟩ := hΩ.1 ε₀ hε₀ hε₀a
    let M := 1+Mφ+Ml+Mr+MΩ
    have hφM : Mφ ≤ M := by dsimp [M]; linarith
    have hlM : Ml ≤ M := by dsimp [M]; linarith
    have hrM : Mr ≤ M := by dsimp [M]; linarith
    have hΩM : MΩ ≤ M := by dsimp [M]; linarith
    refine ⟨M,by dsimp [M]; linarith,?_⟩
    intro δ ε hδ hδε hεle
    dsimp only
    intro j p hp
    have hε : ε ∈ Ioc 0 ε₀ := ⟨hδ.trans hδε,hεle⟩
    have hpow : 0 ≤ ε^χ := Real.rpow_nonneg hε.1.le _
    exact ⟨fun hj => ⟨((hΩb ε hε j hj p hp).1).trans hΩM,
        (hΩc δ ε hδ hδε hεle j hj p hp).trans (mul_le_mul_of_nonneg_right hΩM hpow)⟩,
      fun hj => ⟨((hrb ε hε j hj p hp).1).trans hrM,
        (hrc δ ε hδ hδε hεle j hj p hp).trans (mul_le_mul_of_nonneg_right hrM hpow)⟩,
      fun hj => ⟨((hφb ε hε j hj p hp).1).trans hφM,
        (hφc δ ε hδ hδε hεle j hj p hp).trans (mul_le_mul_of_nonneg_right hφM hpow)⟩,
      fun hj => ⟨((hlb ε hε j hj p hp).1).trans hlM,
        (hlc δ ε hδ hδε hεle j hj p hp).trans (mul_le_mul_of_nonneg_right hlM hpow)⟩⟩
  · refine ⟨fun p => Real.exp (lE p),rE,φE,hs,hΩ.2,hr.2,hφ.2,?_,hrpos,?_⟩
    · simpa only [Real.log_exp] using hl.2
    · intro u hu
      have hh := hmatch u hu 0 0 (by omega) (by omega)
      simp only [iteratedDerivWithin_zero,Function.iterate_zero_apply] at hh
      have hpos := B.solution.2.2.2.2.2.1 (u,0) (B.cone u hu)
      have normalEq {N : ℕ} {f : ℝ × ℝ → ℝ}
          (cf : ContDiffOn ℝ N f (exterior a T)) (j : ℕ) (hj : j ≤ N) :
          ((partialV (exterior a T))^[j] f) (u,0)=
            iteratedDerivWithin j (fun W => f (u,W)) (Icc 0 T) 0 :=
        GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hs.2.1 hu j
          (cf.of_le (by exact_mod_cast hj)) 0 ⟨le_rfl,hT.le⟩
      refine ⟨by dsimp only; rw [hh.2.1,Real.exp_log hpos],hh.2.2,hh.1,?_,?_,?_⟩
      · intro j hj
        rw [normalEq hs.2.2.2.2.1 j hj]
        exact (hmatch u hu j 0 hj (by omega)).1
      · intro j hj
        simp only [Real.log_exp]
        rw [normalEq hlreg j hj]
        exact (hmatch u hu j 0 hj (by omega)).2.1
      · intro j hj
        rw [normalEq hs.2.2.2.1 j hj]
        exact (hmatch u hu 0 j (by omega) hj).2.2
  · intro δ ε hδ hδε hεa
    exact hC4 a δ ε T hδ hδε hεa (haU.trans (min_le_right _ _)) hT
      (hTV.trans (min_le_right _ _)) B F

end CriticalCollapse.C3Fwd
