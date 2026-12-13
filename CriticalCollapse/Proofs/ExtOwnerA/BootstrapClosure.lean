module

public import CriticalCollapse.Proofs.ExtOwnerA.ContinueSource
public import CriticalCollapse.Proofs.ExtOwnerA.EndpointForcing

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-closure:
full-domain original bootstrap bounds and every endpoint clause, including
F, with a single endpoint constant independent of both deltas. The sole
open predecessor is the complete GT-CONT-N52 extension conclusion. -/
theorem mainPropositionAuxiliaryExteriorRegion_bootstrapClosure_of_n52
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    : ∃ Cw : ℝ, 0 < Cw ∧ ∀ δ₁ δ₂ : ℝ,
    1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧
      0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ uIn ε T S : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      0 < T → T ≤ Vstar → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      LocRi191.IsMaximalBackwardDevelopment m →
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let R := Icc uIn (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    ∀ (_hGTContN52 : ∀ i ≤ k-1,
      (ContinuousOn (exteriorQ1 B m.domain b.radius m.radius w δ₁ i) m.domain ∧
      ContinuousOn (exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i) m.domain ∧
      ContinuousOn (exteriorQ3 m.domain ψ (-ε) w i) m.domain ∧
      ContinuousOn (exteriorQ4 m.domain ψ (-ε) w i) m.domain) ∧
      (∀ u ∈ Icc uIn (-ε),
        exteriorQ1 B m.domain b.radius m.radius w δ₁ i (u,0) =
          |((partialV B)^[i+2] b.radius) (u,0)|/|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i (u,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (u,0)|/|u|^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (u,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (u,0) = 0) ∧
      (exteriorQ1 B m.domain b.radius m.radius w δ₁ i (-ε,0) =
          |((partialV B)^[i+2] b.radius) (-ε,0)|/ε^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i (-ε,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (-ε,0)|/ε^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (-ε,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (-ε,0) = 0)),
    R ⊆ m.domain ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius ψ i (u,V)| ≤
        Cw*V*|u|^(((i:ℝ)+2)*w-1)) := by
  obtain ⟨E,Ue,hE,hUe,_hUe1,hend⟩ := p5impA1_endpoint n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨L,Ul,hL,hUl,_hUl1,hlap⟩ := p5impA2 n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨F,Uf,hF,hUf,_hUf1,hforce⟩ := auxiliary_endpoint_forcing n k hn hk Λ κ C_H hΛ hκ hCH
  let Cw := E+L+F+1
  have hCw : 0 < Cw := by dsimp [Cw]; positivity
  have hEC : E ≤ Cw := by dsimp [Cw]; linarith
  have hLC : L ≤ Cw := by dsimp [Cw]; linarith
  have hFC : F ≤ Cw := by dsimp [Cw]; linarith
  have h1C : 1 ≤ Cw := by dsimp [Cw]; linarith
  refine ⟨Cw,hCw,?_⟩
  intro δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  obtain ⟨Uc,Vc,hUc,hUc1,hVc,hVc1,hcont⟩ := p52gCont_of_n52 n k hn hk Λ κ C_H hΛ hκ hCH
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  let U := min Uc (min Ue (min Ul Uf))
  have hU : 0 < U := lt_min hUc (lt_min hUe (lt_min hUl hUf))
  refine ⟨U,Vc,hU,(min_le_left _ _).trans hUc1,hVc,hVc1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
  dsimp only
  intro hN52
  have hT1 : T ≤ 1 := hTV.trans hVc1
  have huC : |uIn| ≤ Uc := huIn.trans (min_le_left _ _)
  have hue : |uIn| ≤ Ue := huIn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hul : |uIn| ≤ Ul := huIn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huf : |uIn| ≤ Uf := huIn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hc := hcont uIn ε T S hε hεin huC hT hTV hS b y hy hy0 hy1 m hmax hN52
  have hhalf := hc.2.2.2.2.2.2
  have hboot : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤
        V*|u|^((i:ℝ)*(Elem.b0c n^2+1)+δ₂) ∧
      exteriorFluxU m.domain (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) b.scalar m.scalar)
        (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) ∧
      exteriorEnergyV m.domain (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) b.scalar m.scalar)
        (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) := by
    intro u hu V hV i hi
    have hh := hhalf u hu V hV i hi
    refine ⟨hh.1.trans ?_,hh.2.1.trans ?_,hh.2.2.1.trans ?_,hh.2.2.2.trans ?_⟩
    all_goals gcongr
    all_goals nlinarith only [hV.1,sq_nonneg V]
  have he := hend uIn ε T S hε hεin hue hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ uIn ⟨le_rfl,by linarith⟩ T ⟨hT.le,le_rfl⟩ hc.1 hboot
  have hl := (hlap uIn ε T S hε hεin hul hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ uIn ⟨le_rfl,by linarith⟩ T ⟨hT.le,le_rfl⟩ hc.1 hboot).1
  have hf := hforce uIn ε T S hε hεin huf hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ uIn ⟨le_rfl,by linarith⟩ T ⟨hT.le,le_rfl⟩ hc.1 hboot
  refine ⟨hc.1,hboot,?_⟩
  intro u hu V hV i hi
  refine ⟨(he u hu V hV i hi).trans ?_,(hl u hu V hV i hi).trans ?_,
    (hboot u hu V hV i hi).2.2.1.trans ?_,(hboot u hu V hV i hi).2.2.2.trans ?_,
    (hf u hu V hV i hi).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEC hV.1) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLC hV.1) (by positivity)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1C (sq_nonneg V)) (Real.rpow_nonneg (abs_nonneg u) _)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1C (sq_nonneg V)) (Real.rpow_nonneg (abs_nonneg u) _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFC hV.1) (by positivity)

end CriticalCollapse.ExtOwnerA
