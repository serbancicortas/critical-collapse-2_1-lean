module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.ConvergenceKit
public import CriticalCollapse.Proofs.C3Fwd.ActualAllJetRates

@[expose] public section
namespace CriticalCollapse.B0ChainANinth
open CriticalCollapse.C3Fwd
open Set Filter Topology P51x289 GtCt14

/-- Graph predecessor P53G-CONV (P52-GAPS L.245-273): assemble all
four source clauses from the actual joint rates and the same classical
solution. Constants precede the cone and every family. -/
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
  obtain ⟨N,Ur,Vr,_hN,hUr,hUr1,hVr,hVr1,H⟩ :=
    p53gConv_actual_all_jet_rates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨Cn,Un,Vn,hCn,hUn,_hUn1,hVn,_hVn1,Hn⟩ :=
    ExtOwnerC.exteriorDifference_uniformNormalRates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Ur Un,min Vr Vn,lt_min hUr hUn,(min_le_left _ _).trans hUr1,
    lt_min hVr hVn,(min_le_left _ _).trans hVr1,?_⟩
  intro a T ha haU hT hTV B F
  obtain ⟨φE,lE,rE,hsol,hlow,hrate,_hnormal,hmatch⟩ :=
    H a T ha (haU.trans (min_le_left _ _)) hT (hTV.trans (min_le_left _ _)) B F
  have hrcomp (ε₀ : ℝ) (he0 : 0 < ε₀) (he0a : ε₀ < -a) := hrate ε₀ ⟨he0,he0a⟩
  have compact (ε₀ : ℝ) (he0 : 0 < ε₀) (he0a : ε₀ < -a) :
      ∃ M > 0,
      (∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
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
      (∀ j ≤ k, TendstoUniformlyOn
        (fun ε => iteratedFDerivWithin ℝ j (F.lapse ε) (exteriorAux a ε₀ T))
        (iteratedFDerivWithin ℝ j (fun p => Real.exp (lE p)) (exteriorAux a ε₀ T))
        (𝓝[>] (0:ℝ)) (exteriorAux a ε₀ T)) ∧
      (∀ j ≤ k+1, TendstoUniformlyOn
        (fun ε => iteratedFDerivWithin ℝ j (F.radius ε) (exteriorAux a ε₀ T))
        (iteratedFDerivWithin ℝ j rE (exteriorAux a ε₀ T))
        (𝓝[>] (0:ℝ)) (exteriorAux a ε₀ T)) ∧
      (∀ j ≤ k, TendstoUniformlyOn
        (fun ε => iteratedFDerivWithin ℝ j (F.scalar ε) (exteriorAux a ε₀ T))
        (iteratedFDerivWithin ℝ j φE (exteriorAux a ε₀ T))
        (𝓝[>] (0:ℝ)) (exteriorAux a ε₀ T)) ∧
      (∀ j ≤ k, TendstoUniformlyOn
        (fun ε => iteratedFDerivWithin ℝ j (fun p => Real.log (F.lapse ε p)) (exteriorAux a ε₀ T))
        (iteratedFDerivWithin ℝ j lE (exteriorAux a ε₀ T))
        (𝓝[>] (0:ℝ)) (exteriorAux a ε₀ T)) := by
    obtain ⟨C,hC,herr⟩ := hrcomp ε₀ he0 he0a
    let D := exteriorAux a ε₀ T
    have hab : a < -ε₀ := by linarith only [he0a]
    have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
    have hDE : D ⊆ exterior a T := prod_mono
      (fun u hu => ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos he0)⟩) Subset.rfl
    have href := Model2.isDoubleNullSolution_mono hsol hDE hD
    have hsub (ε : ℝ) (hε : ε ∈ Ioc 0 ε₀) : D ⊆ exteriorAux a ε T :=
      prod_mono (Icc_subset_Icc le_rfl (by linarith only [hε.2])) Subset.rfl
    have hsf (ε : ℝ) (hε : ε ∈ Ioc 0 ε₀) :=
      Model2.isDoubleNullSolution_mono (F.solution ε hε.1 (hε.2.trans_lt he0a)) (hsub ε hε) hD
    have hε₀1 : ε₀ ≤ 1 := by
      have ha1 := (haU.trans ((min_le_left _ _).trans hUr1)).trans (by norm_num : (1/2:ℝ) ≤ 1)
      rw [abs_of_neg ha] at ha1
      linarith only [he0a,ha1]
    have hl : ContDiffOn ℝ k lE D := by
      simpa only [Real.log_exp] using href.2.2.1.log
        (fun p hp => (href.2.2.2.2.2.1 p hp).ne')
    obtain ⟨⟨Mp,hMp,bp⟩,cp⟩ := @B0ChainANinth.compact_convergence_of_jet_rates k D F.scalar φE ε₀ C χ hD
      (isCompact_Icc.prod isCompact_Icc) he0 hε₀1 hC hχ href.2.2.2.2.1
      (fun ε hε => (hsf ε hε).2.2.2.2.1) (fun ε hε => (herr ε hε).1)
    obtain ⟨⟨Ml,hMl,bl⟩,cl⟩ := @B0ChainANinth.compact_convergence_of_jet_rates k D (fun ε p => Real.log (F.lapse ε p)) lE ε₀ C χ hD
      (isCompact_Icc.prod isCompact_Icc) he0 hε₀1 hC hχ hl
      (fun ε hε => (hsf ε hε).2.2.1.log (fun p hp => ((hsf ε hε).2.2.2.2.2.1 p hp).ne'))
      (fun ε hε => (herr ε hε).2.1)
    obtain ⟨⟨Mr,hMr,br⟩,cr⟩ := @B0ChainANinth.compact_convergence_of_jet_rates (k+1) D F.radius rE ε₀ C χ hD
      (isCompact_Icc.prod isCompact_Icc) he0 hε₀1 hC hχ href.2.2.2.1
      (fun ε hε => (hsf ε hε).2.2.2.1) (fun ε hε => (herr ε hε).2.2.1)
    obtain ⟨⟨Mo,hMo,bo⟩,co⟩ := @B0ChainANinth.compact_convergence_of_jet_rates k D F.lapse (fun p => Real.exp (lE p)) ε₀ C χ hD
      (isCompact_Icc.prod isCompact_Icc) he0 hε₀1 hC hχ href.2.2.1
      (fun ε hε => (hsf ε hε).2.2.1) (fun ε hε => (herr ε hε).2.2.2)
    let M := Mp+Ml+Mr+Mo
    have hMpM : Mp ≤ M := by dsimp [M]; linarith
    have hMlM : Ml ≤ M := by dsimp [M]; linarith
    have hMrM : Mr ≤ M := by dsimp [M]; linarith
    have hMoM : Mo ≤ M := by dsimp [M]; linarith
    refine ⟨M,by dsimp [M]; linarith,?_,co,cr,cp,cl⟩
    intro δ ε hδ hδε hεup
    dsimp only
    intro j p hp
    have hεpos : 0 < ε := hδ.trans hδε
    have enlarge {x y A : ℝ} (hAM : A ≤ M) (h : x ≤ A ∧ y ≤ A*ε^χ) :
        x ≤ M ∧ y ≤ M*ε^χ :=
      ⟨h.1.trans hAM,h.2.trans (mul_le_mul_of_nonneg_right hAM (by positivity))⟩
    exact ⟨fun hj => enlarge hMoM (bo δ ε hδ hδε hεup j hj p hp),
      fun hj => enlarge hMrM (br δ ε hδ hδε hεup j hj p hp),
      fun hj => enlarge hMpM (bp δ ε hδ hδε hεup j hj p hp),
      fun hj => enlarge hMlM (bl δ ε hδ hδε hεup j hj p hp)⟩
  refine ⟨?_,?_,?_⟩
  · intro ε₀ he0 he0a
    obtain ⟨M,hM,hb,_⟩ := compact ε₀ he0 he0a
    exact ⟨M,hM,hb⟩
  · refine ⟨fun p => Real.exp (lE p),rE,φE,hsol,?_,?_,?_,?_,hlow,?_⟩
    · intro ε₀ he0 he0a j hj
      exact (compact ε₀ he0 he0a).choose_spec.2.2.1 j hj
    · intro ε₀ he0 he0a j hj
      exact (compact ε₀ he0 he0a).choose_spec.2.2.2.1 j hj
    · intro ε₀ he0 he0a j hj
      exact (compact ε₀ he0 he0a).choose_spec.2.2.2.2.1 j hj
    · simpa only [Real.log_exp] using
        (show localCkLimit k a T (fun ε p => Real.log (F.lapse ε p)) lE from by
          intro ε₀ he0 he0a j hj
          exact (compact ε₀ he0 he0a).choose_spec.2.2.2.2.2 j hj)
    · intro u hu
      have hh := hmatch u hu 0 0 (by omega) (by omega)
      simp only [iteratedDerivWithin_zero,Function.iterate_zero_apply] at hh
      have hp : (u,0) ∈ exterior a T := ⟨hu,le_rfl,hT.le⟩
      have convertJet {m : ℕ} {f : ℝ × ℝ → ℝ}
          (hf : ContDiffOn ℝ m f (exterior a T)) :
          ((partialV (exterior a T))^[m] f) (u,0) =
            iteratedDerivWithin m (fun W => f (u,W)) (Icc 0 T) 0 :=
        GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hsol.2.1 hu m hf 0 ⟨le_rfl,hT.le⟩
      refine ⟨?_,hh.2.2,hh.1,?_,?_,?_⟩
      · change Real.exp (lE (u,0)) = B.lapse (u,0)
        rw [hh.2.1,Real.exp_log (B.solution.2.2.2.2.2.1 (u,0) (B.cone u hu))]
      · intro j hj
        rw [convertJet (hsol.2.2.2.2.1.of_le (by exact_mod_cast hj))]
        exact (hmatch u hu j 0 hj (by omega)).1
      · intro j hj
        have hlE : ContDiffOn ℝ j lE (exterior a T) := by
          simpa only [Real.log_exp] using
            (hsol.2.2.1.of_le (by exact_mod_cast hj)).log
              (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
        simp only [Real.log_exp]
        rw [convertJet hlE]
        exact (hmatch u hu j 0 hj (by omega)).2.1
      · intro i hi
        rw [convertJet (hsol.2.2.2.1.of_le (by exact_mod_cast hi))]
        exact (hmatch u hu 0 i (by omega) hi).2.2
  · refine ⟨Cn,hCn,?_⟩
    intro δ ε hδ hδε hεa
    exact Hn a δ ε T hδ hδε hεa (haU.trans (min_le_right _ _)) hT
      (hTV.trans (min_le_right _ _)) B F

end CriticalCollapse.B0ChainANinth
