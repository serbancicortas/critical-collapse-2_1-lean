module

public import CriticalCollapse.Proofs.MiscBGA.N52Transfer
public import CriticalCollapse.Proofs.MiscBGA.QuotientQ12
public import CriticalCollapse.Proofs.P51x289.Background
public import CriticalCollapse.Proofs.Mixed204.AuxVanish
public import CriticalCollapse.Proofs.Ext252.RenormalizedPhi
public import CriticalCollapse.Proofs.Ext244.Residual
public import CriticalCollapse.Proofs.Ren227.Main
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.Hyp51Source
public import CriticalCollapse.Proofs.Hyp51.Order45

@[expose] public section
namespace CriticalCollapse.FrontierMG
open Set P51x289 P5a288 Elem

/-- Graph node GT-CONT-N52.
The four prescribed normalized functionals are continuous on the given
auxiliary development, with their exact bottom and corner values. -/
theorem gtContN52 (k n : ℕ) (Λ κ C_H δ₁ δ₂ : ℝ)
    (hCH : 0 < C_H) (_hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < b0c n^2 + 1) :
    ∃ U > 0, ∀ uIn : ℝ, |uIn| ≤ U →
    ∀ ε ∈ Ioo 0 (-uIn), ∀ B : ExteriorBackground k n Λ κ C_H uIn,
    ∀ S > 0, Icc uIn (-ε) ×ˢ Icc (-S) 0 ⊆ B.domain →
    ∀ T > 0, ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1 : ℕ) y (Icc 0 T) →
    y 0 = B.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε B.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S B.lapse B.radius B.scalar y,
    let w := b0c n^2 + 1
    let ψ := Ren227.renormalizedScalarField k B.domain B.scalar m.scalar
    ∀ i ≤ k-1,
      (ContinuousOn (exteriorQ1 B.domain m.domain B.radius m.radius w δ₁ i) m.domain ∧
        ContinuousOn (exteriorQ2 B.domain m.domain B.lapse m.lapse w δ₂ i) m.domain ∧
        ContinuousOn (exteriorQ3 m.domain ψ (-ε) w i) m.domain ∧
        ContinuousOn (exteriorQ4 m.domain ψ (-ε) w i) m.domain) ∧
      (∀ u ∈ Icc uIn (-ε),
        exteriorQ1 B.domain m.domain B.radius m.radius w δ₁ i (u,0) =
          |((partialV B.domain)^[i+2] B.radius) (u,0)|/|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B.domain m.domain B.lapse m.lapse w δ₂ i (u,0) =
          |((partialV B.domain)^[i+1] (fun p => Real.log (B.lapse p))) (u,0)|/|u|^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (u,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (u,0) = 0) ∧
      (exteriorQ1 B.domain m.domain B.radius m.radius w δ₁ i (-ε,0) =
          |((partialV B.domain)^[i+2] B.radius) (-ε,0)|/ε^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B.domain m.domain B.lapse m.lapse w δ₂ i (-ε,0) =
          |((partialV B.domain)^[i+1] (fun p => Real.log (B.lapse p))) (-ε,0)|/ε^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (-ε,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (-ε,0) = 0) ∧
      exteriorQ1 B.domain m.domain B.radius m.radius w δ₁ i (-ε,0) ≤ 1/2 ∧
      exteriorQ2 B.domain m.domain B.lapse m.lapse w δ₂ i (-ε,0) ≤ 1/2 := by
  obtain ⟨Up, hUp, _, hPos⟩ := MiscBGA.bgCepsB1p_uniformCutoff
    (show 0 < C_H+1 by linarith) (show 0 < b0c n^2+1 by positivity)
  obtain ⟨Uc, hUc, _, hCorner⟩ := MiscBGA.gtContN52_cornerValues hCH.le hδ₁₂ hδ₂
  refine ⟨min Up Uc, lt_min hUp hUc, ?_⟩
  intro uIn hU ε hε B S hS hsub T hT y hy hy0 hy1 m
  dsimp only
  have hab : uIn < -ε := by linarith [hε.2]
  have hneg : -ε < 0 := neg_neg_of_pos hε.1
  have hRange (u : ℝ) (hu : u ∈ Icc uIn (-ε)) : u ∈ Ico uIn 0 :=
    ⟨hu.1, hu.2.trans_lt hneg⟩
  have hAbs (u : ℝ) (hu : u ∈ Icc uIn (-ε)) : |u| ≤ |uIn| := by
    rw [abs_of_neg (hRange u hu).2, abs_of_neg (hab.trans hneg)]
    exact neg_le_neg hu.1
  have hrad : ∀ u ∈ Icc uIn (-ε), 0 < B.radius (u,0) := by
    intro u hu
    have hau : 0 < |u| := abs_pos.mpr (hRange u hu).2.ne
    have hsmall := hPos |u| hau ((hAbs u hu).trans (hU.trans (min_le_left _ _)))
    have he := B.h5 u (hRange u hu)
    rw [show b0c n^2+2 = (b0c n^2+1)+1 by ring, Real.rpow_add hau, Real.rpow_one] at he
    have hp := mul_le_mul_of_nonneg_right hsmall hau.le
    have hn : 0 ≤ |u|^(b0c n^2+1)*|u| := by positivity
    have hl := (abs_le.mp he).1
    rw [abs_of_neg (hRange u hu).2] at hl hp hn
    have hbound : C_H * ((-u) ^ (b0c n^2+1) * -u) ≤ (1/4) * -u := by
      calc
        _ ≤ (C_H + 1) * ((-u) ^ (b0c n^2+1) * -u) :=
          mul_le_mul_of_nonneg_right (by linarith) hn
        _ = (C_H + 1) * (-u) ^ (b0c n^2+1) * -u := by ring
        _ ≤ _ := hp
    linarith [(hRange u hu).2]
  have hBU := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (neg_neg_of_pos hS))
  have hsB := Model2.isDoubleNullSolution_mono B.solution hsub hBU
  have hlog : ContDiffOn ℝ k (fun p => Real.log (B.lapse p)) B.domain :=
    B.solution.2.2.1.log (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne')
  have hz : (0:ℝ) ∈ Icc (-S) 0 := ⟨(neg_neg_of_pos hS).le, le_rfl⟩
  have hBase := MiscBGA.gtContN52_originalBackground
    (w := b0c n^2+1) (δ₁ := δ₁) (δ₂ := δ₂) hε.1 hε.2 hT hS hsB hrad
    (fun u hu j hj => Ren227.iterate_partialV_subset hsub hBU B.solution.2.1
      B.solution.2.2.2.1 hj ⟨hu,hz⟩)
    (fun u hu j hj => Ren227.iterate_partialV_subset hsub hBU B.solution.2.1
      hlog hj ⟨hu,hz⟩)
    (fun u hu j hj => Ren227.iterate_partialV_subset hsub hBU B.solution.2.1
      B.solution.2.2.2.2.1 hj ⟨hu,hz⟩) hy hy0 hy1 m
  intro i hi
  obtain ⟨hContinuous,hBottom,hAtCorner⟩ := hBase i hi
  refine ⟨hContinuous,hBottom,hAtCorner,?_⟩
  rw [hAtCorner.1, hAtCorner.2.1]
  have he : -ε ∈ Icc uIn (-ε) := ⟨hab.le, le_rfl⟩
  have hk := m.solution.1
  have hr := B.h8 (-ε) (hRange _ he) (i+2) (by omega)
  have hl := B.h12 (-ε) (hRange _ he) (i+1) (by omega) (by omega)
  have hεU : ε ≤ Uc := by
    have ha := hAbs (-ε) he
    rw [abs_neg, abs_of_pos hε.1] at ha
    exact ha.trans (hU.trans (min_le_right _ _))
  apply hCorner ε hε.1 hεU i
  · simpa only [abs_neg,abs_of_pos hε.1,Nat.cast_add,Nat.cast_ofNat] using hr
  · simpa only [abs_neg,abs_of_pos hε.1,Nat.cast_add,Nat.cast_one] using hl

end CriticalCollapse.FrontierMG
