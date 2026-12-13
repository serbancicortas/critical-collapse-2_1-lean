module

public import CriticalCollapse.Proofs.ExtOwnerA.Continue
public import CriticalCollapse.Proofs.ExtOwnerA.ImproveRay
public import CriticalCollapse.Proofs.ExtOwnerA.ImproveEnergy
public import CriticalCollapse.Proofs.ExtOwnerA.Smallness

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P52G-CONT: every quantitative improvement is supplied by
its proved source export. The sole remaining predecessor is the COMPLETE
GT-CONT-N52 conclusion, including all four extensions and every prescribed
bottom/corner value. No analytic improvement or recurrence is assumed. -/
theorem p52gCont_of_n52
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (δ₁ δ₂ : ℝ)
    (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1)
    :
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
    R ⊆ m.domain ∧ IsDoubleNullSolution k Λ R m.lapse m.radius m.scalar ∧
      ContDiffOn ℝ k m.scalar R ∧
      ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R ∧
      ContDiffOn ℝ (k+1:ℕ) m.radius R ∧
      (∀ m' : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
        R ⊆ m'.domain → ∀ p ∈ R,
          m'.lapse p = m.lapse p ∧ m'.radius p = m.radius p ∧ m'.scalar p = m.scalar p) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  obtain ⟨E,Ue,hE,hUe,_hUe1,hendpoint⟩ := p5impA1_endpoint n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨M,Um,hM,hUm,_hUm1,hray⟩ := p5impA1 n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨L,Ul,hL,hUl,_hUl1,hlapse⟩ := p5impA2 n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨K,Uk,hK,hUk,_hUk1,henergy⟩ := p5impA3A4 n k hn hk Λ κ C_H hΛ hκ hCH
  let Ucap := min Ue (min Um (min Ul Uk))
  have hUcap : 0 < Ucap := lt_min hUe (lt_min hUm (lt_min hUl hUk))
  obtain ⟨Us,Vs,hUs,_hUs1,hUscap,hVs,_hVs1,_hVscap,hsmall⟩ :=
    mainPropositionAuxiliaryExteriorRegion_smallnessChoice (Elem.b0c n^2+1) δ₁ δ₂ K K L M Ucap 1
      hδ₁ hδ₁₂ hδ₂ hK.le hK.le hUcap zero_lt_one
  obtain ⟨U,V,hU,hU1,hUUs,hV,hV1,hVVs,hcont⟩ := p52gCont_of_inputs
    n k hn hk Λ κ C_H hΛ hκ hCH E L K K δ₁ δ₂ Us Vs hδ₁ hδ₁₂ hδ₂ hUs hVs
  refine ⟨U,V,hU,hU1,hV,hV1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
  dsimp only
  intro hN52
  have hT1 : T ≤ 1 := hTV.trans hV1
  have huCap := (huIn.trans hUUs).trans hUscap
  have hue : |uIn| ≤ Ue := huCap.trans (min_le_left _ _)
  have hum : |uIn| ≤ Um := huCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hul : |uIn| ≤ Ul := huCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huk : |uIn| ≤ Uk := huCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hSM := hsmall uIn T (by linarith) (huIn.trans hUUs) hT.le (hTV.trans hVVs) ε hε hεin
  have huIn1 : |uIn| ≤ 1 := (huIn.trans hU1).trans (by norm_num)
  have hx (a u : ℝ) (ha : a ∈ Icc uIn (-ε)) (hu : u ∈ Icc a (-ε)) :
      0 < |u| ∧ |u| ≤ |uIn| ∧ |u| ≤ 1 := by
    have hu0 : u < 0 := by linarith [hu.2]
    have hui0 : uIn < 0 := by linarith
    have hau : |u| ≤ |uIn| := by rw [abs_of_neg hu0,abs_of_neg hui0]; linarith [ha.1,hu.1]
    exact ⟨abs_pos.mpr hu0.ne,hau,hau.trans huIn1⟩
  refine hcont uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax hN52 ?_ ?_ ?_ ?_
  · intro a ha t ht hrect hboot
    have he := hendpoint uIn ε T S hε hεin hue hT hT1 hS b y hy hy0 hy1 m
      δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
    have hm := hray uIn ε T S hε hεin hum hT hT1 hS b y hy hy0 hy1 m
      δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
    refine ⟨?_,?_,hm.2 hSM.2.2.2⟩
    · intro u hu v hv
      have hh := he u hu v hv 0 (by omega)
      simpa only [Nat.zero_add,Nat.cast_zero,zero_add,Function.iterate_one] using hh
    · intro u hu v hv i hi hik
      have hh := he u hu v hv i hik
      have hp := Real.rpow_le_rpow_of_exponent_ge (hx a u ha hu).1 (hx a u ha hu).2.2
        (show ((i:ℝ)+1)*(Elem.b0c n^2+1)+δ₂+1 ≤ ((i:ℝ)+2)*(Elem.b0c n^2+1)+1 by nlinarith)
      have hh' := hh.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hE.le hv.1))
      have hs : 0 ≤ ∑ j ∈ Finset.range i, |u|^(((i-j:ℕ):ℝ)*(Elem.b0c n^2+1))*
          |((partialV m.domain)^[j+1] m.radius) (u,v)-
            ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j+1] b.radius) (u,0)| :=
        Finset.sum_nonneg (fun j hj => mul_nonneg (by positivity) (abs_nonneg _))
      nlinarith only [hh',mul_nonneg hE.le hs]
  · intro a ha t ht hrect hboot
    have hl := hlapse uIn ε T S hε hεin hul hT hT1 hS b y hy hy0 hy1 m
      δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
    refine ⟨?_,hl.2 hSM.2.2.1⟩
    intro u hu v hv i hi
    have hh := hl.1 u hu v hv i hi
    have he : 0 ≤ L*v*ε^(((i:ℝ)+1)*(Elem.b0c n^2+1)) :=
      mul_nonneg (mul_nonneg hL.le hv.1) (Real.rpow_nonneg hε.le _)
    nlinarith only [hh,he]
  · intro a ha t ht hrect hboot
    have he := henergy uIn ε T S hε hεin huk hT hT1 hS b y hy hy0 hy1 m
      δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
    have hh := mainPropositionAuxiliaryExteriorRegion_improveA3_of_inputs n k K hK.le
      (by linarith : 0 ≤ δ₁) ht.2 hT1
      (fun u hu => ⟨(hx a u ha hu).1,(hx a u ha hu).2.1⟩) huIn1
      ⟨(fun u hu v hv i hi => (he.1 u hu v hv i hi).2),he.2.2⟩
    exact ⟨hh.1,hh.2 hSM.2.1⟩
  · intro a ha t ht hrect hboot
    have he := henergy uIn ε T S hε hεin huk hT hT1 hS b y hy hy0 hy1 m
      δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
    exact ⟨(fun u hu v hv i hi => (he.1 u hu v hv i hi).1),he.2.1 hSM.1⟩

end CriticalCollapse.ExtOwnerA
