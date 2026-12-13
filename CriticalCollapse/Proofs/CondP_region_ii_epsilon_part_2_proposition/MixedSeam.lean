module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.SeamJets
public import CriticalCollapse.Proofs.RrChainD.MixedChartTransfer

@[expose] public section

namespace CriticalCollapse.Cond

open Set BdFam DoubleNull Gt36 RrChainD Rrx294

/-- The actual renormalized pullback of a mixed development has the same
Bondi jets at the seam as its native first-strip restriction. -/
theorem regionIIEpsilonPart2_mixedSeam
    {uIn t V Λ : ℝ} (hu : uIn < t) (hV : V < 0)
    {M D₁ : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ M O r φ)
    (hPos : ∀ p ∈ M, 0 < partialV M r p)
    (hLower : D₁ ⊆ M) (hD₁ : UniqueDiffOn ℝ D₁)
    {K Ki χ : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K Ki (Icc V 0) (Icc (K V) (K 0)))
    (hCover : (Icc uIn t ×ˢ Icc (K V) (K 0)) ⊆ M)
    (hχ : IsIncrDiffeoOn 4 χ (Function.invFunOn χ (Icc V 0)) (Icc V 0) (Icc (χ V) 0))
    (hχ₀ : χ 0 = 0)
    {H : ℝ → ℝ} (hDensity : ∀ z ∈ Icc V 0, derivWithin χ (Icc V 0) z = Real.exp (H z)) :
    let iχ := Function.invFunOn χ (Icc V 0)
    let S := strip2 uIn t (χ V)
    let O₂ := fun p : ℝ × ℝ => O (p.1,K (iχ p.2)) *
      derivWithin K (Icc V 0) (iχ p.2) * Real.exp (-H (iχ p.2))
    let r₂ := fun p : ℝ × ℝ => r (p.1,K (iχ p.2))
    let φ₂ := fun p : ℝ × ℝ => φ (p.1,K (iχ p.2))
    ∀ u ∈ Icc uIn t, (u,K V) ∈ D₁ →
      (∀ q : KFamily, q.value S O₂ r₂ φ₂ (u,χ V) = q.value D₁ O r φ (u,K V)) ∧
      bondiGammabar S r₂ (u,χ V) = bondiGammabar D₁ r (u,K V) ∧
      partialU S φ₂ (u,χ V) = partialU D₁ φ (u,K V) := by
  intro iχ S O₂ r₂ φ₂ u hI hp
  let B := Icc uIn t ×ˢ Icc V 0
  let T := Icc uIn t ×ˢ Icc (K V) (K 0)
  let O₀ := fun p : ℝ × ℝ => O (p.1,K p.2) * derivWithin K (Icc V 0) p.2
  let r₀ := fun p : ℝ × ℝ => r (p.1,K p.2)
  let φ₀ := fun p : ℝ × ℝ => φ (p.1,K p.2)
  have hUB : UniqueDiffOn ℝ B := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hV)
  have hR := strip2G_mixedRectangleReparam hu hK
  have hUT : UniqueDiffOn ℝ T := hR.uniqueDiffOn_image (by norm_num) hUB
  have hS : S = Icc uIn t ×ˢ Icc (χ V) 0 := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  have hW := strip2G_mixedRectangleReparam hu
    (show IsIncrDiffeoOn 4 χ iχ (Icc V 0) (Icc (χ V) (χ 0)) by rwa [hχ₀])
  rw [hχ₀, ← hS] at hW
  have hBV : B = strip2 uIn t V := by
    ext p
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
  have hPhys : IsDoubleNullSolution 3 Λ B O₀ r₀ φ₀ :=
    hBV.symm ▸ strip2G_physicalSolution_fromMixed hu hV hK hSol hCover
  have hPhysV (p : ℝ × ℝ) (hp : p ∈ B) : 0 < partialV B r₀ p := by
    have hpT : (p.1,K p.2) ∈ T := ⟨hp.1,hK.mapsTo hp.2⟩
    have hsT := Model2.isDoubleNullSolution_mono hSol hCover hUT
    have hd := (partials_r_of_reparam (k := 3) (r := r₀) hR.symm (by norm_num) hUT
      (hsT.2.2.2.1.of_le (by norm_num))
      (fun z hz => show r (id z.1,K (Ki z.2)) = r z by
        rw [id_eq,hK.rightInvOn hz.2,Prod.mk.eta]) hpT).2
    simp only [id_eq,hK.leftInvOn hp.2] at hd
    rw [hd, Model2.partialV_subset hCover hUT hpT
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hCover hpT))]
    exact mul_pos (hK.derivWithin_pos (by norm_num) hp.2) (hPos _ (hCover hpT))
  have hId (p : ℝ × ℝ) (hp : p ∈ B) : derivWithin id (Icc uIn t) p.1 = 1 :=
    (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Icc hu _ hp.1)
  have hO₁ (p : ℝ × ℝ) (hp : p ∈ B) :
      O (p.1,K p.2) = O₀ p /
        (derivWithin id (Icc uIn t) p.1 * derivWithin K (Icc V 0) p.2) := by
    simp only [hId p hp,one_mul,O₀,mul_div_cancel_right₀ _ (hK.derivWithin_pos (by norm_num) hp.2).ne']
  have hLeft (z : ℝ) (hz : z ∈ Icc V 0) : iχ (χ z) = z := hχ.leftInvOn hz
  have hO₂ (p : ℝ × ℝ) (hp : p ∈ B) :
      O₂ (p.1,χ p.2) = O₀ p /
        (derivWithin id (Icc uIn t) p.1 * derivWithin χ (Icc V 0) p.2) := by
    simp only [O₂, hLeft _ hp.2, O₀, hId p hp, one_mul, hDensity _ hp.2,
      Real.exp_neg, div_eq_mul_inv]
  have hz : (u,V) ∈ B := ⟨hI,le_rfl,hV.le⟩
  obtain ⟨hJet,hBar,hNull⟩ :=
    regionIIEpsilonPart2_bondiOutgoingGauges (r₁ := r₂) (φ₁ := φ₂) (r₂ := r) (φ₂ := φ)
      Subset.rfl Subset.rfl hPhys hUB hUB hPhysV hW hR
      (fun p hp => by simp only [r₂,hLeft _ hp.2,r₀]) (fun _ _ => rfl)
      (fun p hp => by simp only [φ₂,hLeft _ hp.2,φ₀]) (fun _ _ => rfl) hO₂ hO₁ hz hz
  have hzT : (u,K V) ∈ T := ⟨hI,hK.mapsTo hz.2⟩
  obtain ⟨hJet',hBar',hNull'⟩ := regionIIEpsilonPart2_bondiRestriction hSol hCover hLower
    hUT hD₁ hzT hp (hPos _ (hCover hzT))
  exact ⟨fun q => (hJet q).trans (hJet' q), hBar.trans hBar', hNull.trans hNull'⟩

end CriticalCollapse.Cond
