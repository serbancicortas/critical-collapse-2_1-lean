module

public import CriticalCollapse.Proofs.ExtOwnerC.FrechetReference
public import CriticalCollapse.Proofs.C3Fwd.ActualAllJetRates
public import CriticalCollapse.Proofs.ExtOwnerC.NormalRatesComplete

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set Filter Topology P51x289 GtCt14

/-- Graph node P53G-CONV (P52-GAPS L245–273): all four complete source
clauses for the actual family. Compact constants precede both family
parameters; the same classical limit supplies every convergence and
matching clause. All predecessors are instantiated internally. -/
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
  obtain ⟨N,Uc,Vc,_hN,hUc,hUc1,hVc,hVc1,hclass⟩ :=
    C3Fwd.p53gConv_actual_all_jet_rates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨C,Un,Vn,hC,hUn,_hUn1,hVn,_hVn1,hnormal⟩ :=
    exteriorDifference_uniformNormalRates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Uc Un,min Vc Vn,lt_min hUc hUn,(min_le_left _ _).trans hUc1,
    lt_min hVc hVn,(min_le_left _ _).trans hVc1,?_⟩
  intro a T ha haU hT hTV B F
  obtain ⟨φE,lE,rE,hsol,hlow,hrates,_hslices,hmatch⟩ := hclass a T ha
    (haU.trans (min_le_left _ _)) hT (hTV.trans (min_le_left _ _)) B F
  have hlog : ContDiffOn ℝ k lE (exterior a T) := by
    simpa only [Real.log_exp] using
      (hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne'))
  have hΩ := exterior_classical_reference_rates k hT hχ hsol.2.2.1
    (fun ε hε hεa => (F.solution ε hε hεa).2.2.1)
    (by
      intro ε₀ hε₀
      obtain ⟨R,hR,hr⟩ := hrates ε₀ hε₀
      exact ⟨R,hR,fun ε hε => (hr ε hε).2.2.2⟩)
  have hr := exterior_classical_reference_rates (k+1) hT hχ hsol.2.2.2.1
    (fun ε hε hεa => (F.solution ε hε hεa).2.2.2.1)
    (by
      intro ε₀ hε₀
      obtain ⟨R,hR,hr⟩ := hrates ε₀ hε₀
      exact ⟨R,hR,fun ε hε => (hr ε hε).2.2.1⟩)
  have hφ := exterior_classical_reference_rates k hT hχ hsol.2.2.2.2.1
    (fun ε hε hεa => (F.solution ε hε hεa).2.2.2.2.1)
    (by
      intro ε₀ hε₀
      obtain ⟨R,hR,hr⟩ := hrates ε₀ hε₀
      exact ⟨R,hR,fun ε hε => (hr ε hε).1⟩)
  have hl := exterior_classical_reference_rates k hT hχ hlog
    (fun ε hε hεa => ((F.solution ε hε hεa).2.2.1.log
      (fun p hp => ((F.solution ε hε hεa).2.2.2.2.2.1 p hp).ne')))
    (by
      intro ε₀ hε₀
      obtain ⟨R,hR,hr⟩ := hrates ε₀ hε₀
      exact ⟨R,hR,fun ε hε => (hr ε hε).2.1⟩)
  refine ⟨?_,?_,?_⟩
  · intro ε₀ hε₀ hε₀a
    obtain ⟨MΩ,hMΩ,bΩ⟩ := hΩ.1 ε₀ hε₀ hε₀a
    obtain ⟨Mr,hMr,br⟩ := hr.1 ε₀ hε₀ hε₀a
    obtain ⟨Mφ,hMφ,bφ⟩ := hφ.1 ε₀ hε₀ hε₀a
    obtain ⟨Ml,hMl,bl⟩ := hl.1 ε₀ hε₀ hε₀a
    let M := MΩ+Mr+Mφ+Ml
    have grow {x y z ε : ℝ} (hx : x ≤ y ∧ z ≤ y*ε^χ)
        (hy : y ≤ M) (hε : 0 < ε) : x ≤ M ∧ z ≤ M*ε^χ :=
      ⟨hx.1.trans hy,hx.2.trans (mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hε.le χ))⟩
    refine ⟨M,by dsimp [M]; linarith,?_⟩
    intro δ ε hδ hδε hεε₀
    dsimp only
    intro j p hp
    exact ⟨fun hj => grow (bΩ δ ε hδ hδε hεε₀ j hj p hp)
        (by dsimp [M]; linarith) (hδ.trans hδε),
      fun hj => grow (br δ ε hδ hδε hεε₀ j hj p hp)
        (by dsimp [M]; linarith) (hδ.trans hδε),
      fun hj => grow (bφ δ ε hδ hδε hεε₀ j hj p hp)
        (by dsimp [M]; linarith) (hδ.trans hδε),
      fun hj => by
        simpa only [Real.log_exp] using grow (bl δ ε hδ hδε hεε₀ j hj p hp)
          (by dsimp [M]; linarith) (hδ.trans hδε)⟩
  · refine ⟨fun p => Real.exp (lE p),rE,φE,hsol,hΩ.2,hr.2,hφ.2,?_,hlow,?_⟩
    · simpa only [Real.log_exp] using hl.2
    · intro u hu
      have hzero := hmatch u hu 0 0 (by omega) (by omega)
      simp only [iteratedDerivWithin_zero,Function.iterate_zero_apply] at hzero
      have hpos := B.solution.2.2.2.2.2.1 (u,0) (B.cone u hu)
      have convertJet {m : ℕ} {f : ℝ × ℝ → ℝ}
          (hf : ContDiffOn ℝ m f (exterior a T)) (j : ℕ) (hj : j ≤ m) :
          ((partialV (exterior a T))^[j] f) (u,0) =
            iteratedDerivWithin j (fun V => f (u,V)) (Icc 0 T) 0 :=
        GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT)
          ((uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hT)) hu j
          (hf.of_le (by exact_mod_cast hj)) 0 ⟨le_rfl,hT.le⟩
      refine ⟨?_,hzero.2.2,hzero.1,?_,?_,?_⟩
      · change Real.exp (lE (u,0)) = B.lapse (u,0)
        rw [hzero.2.1,Real.exp_log hpos]
      · intro j hj
        rw [convertJet hsol.2.2.2.2.1 j hj]
        exact (hmatch u hu j 0 hj (by omega)).1
      · intro j hj
        simp only [Real.log_exp]
        rw [convertJet hlog j hj]
        exact (hmatch u hu j 0 hj (by omega)).2.1
      · intro j hj
        rw [convertJet hsol.2.2.2.1 j hj]
        exact (hmatch u hu 0 j (by omega) hj).2.2
  · refine ⟨C,hC,?_⟩
    intro δ ε hδ hδε hεa
    exact hnormal a δ ε T hδ hδε hεa (haU.trans (min_le_right _ _)) hT
      (hTV.trans (min_le_right _ _)) B F

end CriticalCollapse.ExtOwnerC
