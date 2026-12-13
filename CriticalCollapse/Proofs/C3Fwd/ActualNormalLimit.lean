module

public import CriticalCollapse.Proofs.C3Fwd.NormalSliceLimit

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289

/-- Graph node P53G-CONV, actual-family normal part of C2/C3/C4
(P52-GAPS L268–273): one set of limit fields has classical normal slice
regularity, all normal derivative limits, the source uniform rate and
all incoming normal jets. Every input estimate is instantiated internally.
The remaining full-node obligation is joint regularity and higher pure-u
Cauchy induction; no joint solution is claimed by this normal result. -/
theorem p53gConv_actual_normal_limits
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ C U Vstar : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∃ φE lE rE : ℝ × ℝ → ℝ,
      (∀ u ∈ Ico a 0,
        ContDiffOn ℝ k (fun V => φE (u,V)) (Icc 0 T) ∧
        ContDiffOn ℝ k (fun V => lE (u,V)) (Icc 0 T) ∧
        ContDiffOn ℝ (k+1:ℕ) (fun V => rE (u,V)) (Icc 0 T)) ∧
      (∀ u ∈ Ico a 0, ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        TendstoUniformlyOn
          (fun ε V => iteratedDerivWithin j (fun W => F.scalar ε (u,W)) (Icc 0 T) V)
          (iteratedDerivWithin j (fun W => φE (u,W)) (Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc 0 T) ∧
        TendstoUniformlyOn
          (fun ε V => iteratedDerivWithin j (fun W => Real.log (F.lapse ε (u,W))) (Icc 0 T) V)
          (iteratedDerivWithin j (fun W => lE (u,W)) (Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc 0 T) ∧
        TendstoUniformlyOn
          (fun ε V => iteratedDerivWithin m (fun W => F.radius ε (u,W)) (Icc 0 T) V)
          (iteratedDerivWithin m (fun W => rE (u,W)) (Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc 0 T)) ∧
      (∀ ε : ℝ, 0 < ε → ε < -a → ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
        ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        |iteratedDerivWithin j (fun W => F.scalar ε (u,W)) (Icc 0 T) V-
          iteratedDerivWithin j (fun W => φE (u,W)) (Icc 0 T) V|+
        |iteratedDerivWithin j (fun W => Real.log (F.lapse ε (u,W))) (Icc 0 T) V-
          iteratedDerivWithin j (fun W => lE (u,W)) (Icc 0 T) V|+
        |iteratedDerivWithin m (fun W => F.radius ε (u,W)) (Icc 0 T) V-
          iteratedDerivWithin m (fun W => rE (u,W)) (Icc 0 T) V| ≤ C*ε^χ) ∧
      (∀ u ∈ Ico a 0, ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        iteratedDerivWithin j (fun W => φE (u,W)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] B.scalar) (u,0) ∧
        iteratedDerivWithin j (fun W => lE (u,W)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0) ∧
        iteratedDerivWithin m (fun W => rE (u,W)) (Icc 0 T) 0 =
          ((partialV B.domain)^[m] B.radius) (u,0)) := by
  obtain ⟨C,U,Vstar,hC,hU,hU1,hV,hV1,hrates⟩ :=
    ExtOwnerC.exteriorDifference_uniformNormalRates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨3*C,U,Vstar,by positivity,hU,hU1,hV,hV1,?_⟩
  intro a T ha haU hT hTV B F
  have hs (ε : ℝ) (hε : 0 < ε) (hεa : ε < -a) := F.solution ε hε hεa
  have hl (ε : ℝ) (hε : 0 < ε) (hεa : ε < -a) :
      ContDiffOn ℝ k (fun p => Real.log (F.lapse ε p)) (exteriorAux a ε T) :=
    (hs ε hε hεa).2.2.1.log (fun p hp => ((hs ε hε hεa).2.2.2.2.2.1 p hp).ne')
  have hRate (δ ε : ℝ) (hδ : 0 < δ) (hδε : δ < ε) (hεa : ε < -a)
      (p : ℝ × ℝ) (hp : p ∈ exteriorAux a ε T) (j m : ℕ) (hj : j ≤ k) (hm : m ≤ k+1) :=
    (hrates a δ ε T hδ hδε hεa haU hT hTV B F p hp).1 j m hj hm
  obtain ⟨φE,hφ,hφr⟩ := p53gConv_normal_slice_limit (C := C) ha hT hχ
    (fun ε hε hεa => (hs ε hε hεa).2.2.2.2.1)
    (by intro δ ε hδ hδε hεa p hp j hj
        have hh := hRate δ ε hδ hδε hεa p hp j 0 hj (by omega)
        simp only [Function.iterate_zero_apply] at hh
        simp only [exteriorAux]
        linarith only [hh,abs_nonneg (((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j]
          (fun q => Real.log (F.lapse δ q)-Real.log (F.lapse ε q))) p),
          abs_nonneg (F.radius δ p-F.radius ε p)])
  obtain ⟨lE,hlE,hlr⟩ := p53gConv_normal_slice_limit (C := C) ha hT hχ hl
    (by intro δ ε hδ hδε hεa p hp j hj
        have hh := hRate δ ε hδ hδε hεa p hp j 0 hj (by omega)
        simp only [Function.iterate_zero_apply] at hh
        simp only [exteriorAux]
        linarith only [hh,abs_nonneg (((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j]
          (fun q => F.scalar δ q-F.scalar ε q)) p),abs_nonneg (F.radius δ p-F.radius ε p)])
  obtain ⟨rE,hrE,hrr⟩ := p53gConv_normal_slice_limit (C := C) ha hT hχ
    (fun ε hε hεa => (hs ε hε hεa).2.2.2.1)
    (by intro δ ε hδ hδε hεa p hp j hj
        have hh := hRate δ ε hδ hδε hεa p hp 0 j (by omega) hj
        simp only [Function.iterate_zero_apply] at hh
        simp only [exteriorAux]
        linarith only [hh,abs_nonneg (F.scalar δ p-F.scalar ε p),
          abs_nonneg (Real.log (F.lapse δ p)-Real.log (F.lapse ε p))])
  refine ⟨φE,lE,rE,fun u hu => ⟨(hφ u hu).1,(hlE u hu).1,(hrE u hu).1⟩,
    fun u hu j m hj hm => ⟨(hφ u hu).2 j hj,(hlE u hu).2 j hj,(hrE u hu).2 m hm⟩,?_,?_⟩
  · intro ε hε hεa u hu V hV j m hj hm
    have h1 := hφr ε hε hεa u hu V hV j hj
    have h2 := hlr ε hε hεa u hu V hV j hj
    have h3 := hrr ε hε hεa u hu V hV m hm
    linarith
  · intro u hu j m hj hm
    have matchJet {N q : ℕ} {X : ℝ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {b : ℝ}
        (hq : q ≤ N)
        (hreg : ∀ ε : ℝ, 0 < ε → ε < -a → ContDiffOn ℝ N (X ε) (exteriorAux a ε T))
        (ht : TendstoUniformlyOn
          (fun ε V => iteratedDerivWithin q (fun W => X ε (u,W)) (Icc 0 T) V)
          (iteratedDerivWithin q (fun W => g (u,W)) (Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc 0 T))
        (hmatch : ∀ ε : ℝ, 0 < ε → ε < -a → u ∈ Icc a (-ε) →
          ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[q] (X ε)) (u,0)=b) :
        iteratedDerivWithin q (fun W => g (u,W)) (Icc 0 T) 0=b := by
      have ht0 := ht.tendsto_at (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      apply tendsto_nhds_unique ht0
      apply tendsto_const_nhds.congr'
      have he : 0 < -u/2 := by linarith [hu.2]
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds] with ε hε hεu
      have hεa : ε < -a := by linarith [hu.1,hu.2]
      have huD : u ∈ Icc a (-ε) := ⟨hu.1,by linarith [hu.2]⟩
      have hD := (uniqueDiffOn_Icc (show a < -ε by linarith)).prod (uniqueDiffOn_Icc hT)
      have hh := GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hD huD q
        ((hreg ε hε hεa).of_le (by exact_mod_cast hq)) 0 ⟨le_rfl,hT.le⟩
      exact ((hmatch ε hε hεa huD).symm.trans hh)
    refine ⟨matchJet hj (fun ε hε hεa => (hs ε hε hεa).2.2.2.2.1) ((hφ u hu).2 j hj)
        (fun ε hε hεa huD => (ExtOwnerC.exteriorAuxiliaryFamily_normalJets B F hε hεa hT u huD).2.2 j hj),
      matchJet hj hl ((hlE u hu).2 j hj)
        (fun ε hε hεa huD => (ExtOwnerC.exteriorAuxiliaryFamily_normalJets B F hε hεa hT u huD).2.1 j hj),
      matchJet hm (fun ε hε hεa => (hs ε hε hεa).2.2.2.1) ((hrE u hu).2 m hm)
        (fun ε hε hεa huD => (ExtOwnerC.exteriorAuxiliaryFamily_normalJets B F hε hεa hT u huD).1 m hm)⟩

end CriticalCollapse.C3Fwd
