module

public import CriticalCollapse.Proofs.P66ExtA.FixedRectangleDifference
public import CriticalCollapse.Proofs.Remainder.D2Assembly
public import CriticalCollapse.Proofs.Remainder.Bd2Spacetime

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Elem P66ExtA Remainder

set_option autoImplicit false

/-- Graph nodes EXT-C1 and EXT-BD2 (EXTE-CLOSE §§3 and 5).
For the two given solutions on a fixed normalized exterior rectangle,
the incoming zeroth Bondi shift and scalar rows and the common terminal
corner data suffice for the first-order null and six second-order Bondi
comparisons. The radial derivatives are taken on each solution's actual
closed radial image. -/
theorem exteriorFixedRectangle_bondiFromIncomingRows
    (n : ℕ) (hn : 4 ≤ n) {Λ η A CD S : ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hηsmall : η ≤ (2 - b0alpha n) / 4)
    (hA : 4 ≤ A) (hCD : 0 < CD) (hS : 0 < S) :
    let q := b0c n ^ 2
    let α := b0alpha n
    ∃ U ∈ Ioc (0 : ℝ) 1, ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ KC > 0, ∃ KB > 0,
    ∀ {a W ε : ℝ}, a < uEps ε → |a| ≤ U → W ∈ Ioc (0 : ℝ) 1 → ε ∈ Ioo 0 δ →
    ∀ {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ},
    let b := uEps ε
    let Q := exteriorRectangle a b W
    IsDoubleNullSolution 3 Λ Q Ω r φ → IsDoubleNullSolution 3 Λ Q ΩE rE φE →
    (∀ O R F : ℝ × ℝ → ℝ,
      (O,R,F) = (Ω,r,φ) ∨ (O,R,F) = (ΩE,rE,φE) → ∀ p ∈ Q,
      |p.1| / S ≤ R p ∧ |R p| ≤ S * |p.1| ∧
      |p.1| ^ (q+2) / S ≤ partialV Q R p ∧ |partialV Q R p| ≤ S * |p.1| ^ (q+2) ∧
      |partialV Q (partialV Q R) p| ≤ S * |p.1| ^ (2*(q+1)+1) ∧
      |O p| ≤ S * |p.1| ^ q ∧
      |partialV Q F p| ≤ S * |p.1| ^ (q+1) ∧
      |partialV Q (partialV Q F) p| ≤ S * |p.1| ^ (2*(q+1)) ∧
      |partialU Q F p| ≤ S / |p.1| ∧ |partialU Q R p| ≤ S ∧
      |partialV Q (fun z => Real.log (O z)) p| ≤ S * |p.1| ^ (q+1)) →
    (∀ u ∈ Icc a b,
      |r (u,0) + u/2| ≤ A * |u| ^ (q+2) ∧
      |partialU Q r (u,0) + 1/2| ≤ A * |u| ^ (q+1) ∧
      abs (partialU Q φ (u,0) - b0c n / |u|) ≤ A * |u| ^ (1-α)) →
    rE (b,0) = r (b,0) →
    Real.log (ΩE (b,0)) = -ε*q*(2-ε)*Real.log |b| + Real.log (Ω (b,0)) →
    (∀ u ∈ Icc a b,
      |Gt36.bondiGammabar Q rE (u,0) - Gt36.bondiGammabar Q r (u,0)| ≤
        CD * ε * |u| ^ (2-η) ∧
      |partialU Q φE (u,0) - (1-ε)*partialU Q φ (u,0)| ≤
        CD * ε * |u| ^ (1-α-η)) →
    (∀ p ∈ Q,
      |partialV Q rE p - partialV Q r p| ≤ KB * ε * |p.1| ^ (q+2-η) ∧
      |partialV Q (partialV Q rE) p - partialV Q (partialV Q r) p| ≤
        KB * ε * |p.1| ^ (2*(q+1)+1-η) ∧
      |partialV Q (partialV Q φE) p - (1-ε)*partialV Q (partialV Q φ) p| ≤
        KB * ε * |p.1| ^ (2*(q+1)-η)) ∧
    (∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ p ∈ Q,
      |rE p - r p| ≤ KC * ε * |p.1| ^ (q+2-loss) ∧
      |partialU Q rE p - partialU Q r p| ≤
        KC * ε * (|p.1| ^ (2-loss) + p.2 * |p.1| ^ (q+1-loss)) ∧
      |partialU Q φE p - (1-ε)*partialU Q φ p| ≤ KC * ε * |p.1| ^ (1-α-loss) ∧
      |partialV Q φE p - (1-ε)*partialV Q φ p| ≤ KC * ε * |p.1| ^ (q+1-loss)) ∧
    let I := Icc (0 : ℝ) W
    ∀ u ∈ Icc a b,
      let R := fun v => r (u,v)
      let RE := fun v => rE (u,v)
      let J := Icc (R 0) (R W)
      let JE := Icc (RE 0) (RE W)
      let V := Function.invFunOn R I
      let VE := Function.invFunOn RE I
      let γ := fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ)
      let γE := fun ρ => Gt36.bondiGamma Q ΩE rE (u,VE ρ)
      let g := fun ρ => Gt36.bondiGammabar Q r (u,V ρ)
      let gE := fun ρ => Gt36.bondiGammabar Q rE (u,VE ρ)
      let Φ := fun ρ => φ (u,V ρ)
      let ΦE := fun ρ => φE (u,VE ρ)
      let N := fun ρ => partialU Q φ (u,V ρ)
      let NE := fun ρ => partialU Q φE (u,VE ρ)
      ∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ v ∈ I,
      (∀ i ≤ 2,
        |iteratedDerivWithin i γE JE (RE v) - iteratedDerivWithin i γ J (R v)| ≤
          KB * ε * |u| ^ (-((i : ℝ)+2)-loss)) ∧
      |gE (RE v) - g (R v)| ≤ KB * ε * (|u| ^ (2-loss) + v*|u| ^ (q+1-loss)) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |iteratedDerivWithin j gE JE (RE v) - iteratedDerivWithin j g J (R v)| ≤
          KB * ε * |u| ^ (-(j : ℝ)-loss)) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |iteratedDerivWithin j ΦE JE (RE v) - (1-ε)*iteratedDerivWithin j Φ J (R v)| ≤
          KB * ε * |u| ^ (-(j : ℝ)-loss)) ∧
      |NE (RE v) - (1-ε)*N (R v)| ≤ KB * ε * |u| ^ (1-α-loss) ∧
      |derivWithin NE JE (RE v) - (1-ε)*derivWithin N J (R v)| ≤
        KB * ε * |u| ^ (-2-loss) := by
  intro q α
  have hq : (7 : ℝ)/8 ≤ q ∧ q < 1 := (b0Par_c_sq_mem n hn).1
  have hq₀ : 0 ≤ q := by linarith only [hq.1]
  have hgap : 0 < 2 - α ∧ 2 - α < 1 := (b0Par_two_sub_alpha n hn).2
  have hα : α ≤ 2 := by linarith only [hgap.1]
  have hηq : η ≤ q := by linarith only [hηsmall,hgap.2,hq.1]
  have hη₁ : η ∈ Icc (0 : ℝ) 1 := ⟨hη.le,hηq.trans hq.2.le⟩
  obtain ⟨U,hU,hU₁,δ₁,hδ₁,hδ₁₁,CB,hCB,KC,hKC,hFirst⟩ :=
    exteriorDifference_on_fixedRectangle n hn (Λ := Λ) hη hηsmall hA hCD hS
  obtain ⟨δ₂,hδ₂,hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (bn01_rpow_le_eps hη)
  obtain ⟨KD,hKD,hSecond⟩ := extD2_from_physical_first_order (Λ := Λ)
    (KC := KC) (DB := CB) hS hKC hCB.le hq₀ hα hη₁ hηq
  obtain ⟨KB,hKB,hBondi⟩ := extBd2_from_physical_estimates
    (DC := KC) (DB := CB) (DD := KD) hS hKC.le hCB.le hKD.le hΛ.le hq₀ hα hη.le
  refine ⟨U,⟨hU,hU₁⟩,min δ₁ δ₂,⟨lt_min hδ₁ hδ₂,(min_le_left _ _).trans hδ₁₁⟩,
    KC,hKC,max (max CB KD) KB,hKB.trans_le (le_max_right _ _),?_⟩
  intro a W ε hab ha hW hε Ω r φ ΩE rE φE b Q hSol hSolE hSize hLead hR hLog hEdges
  have he₁ : ε ∈ Ioo 0 δ₁ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have he₂ : ε ∈ Ioo 0 δ₂ := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  have he : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le,he₁.2.le.trans hδ₁₁⟩
  have hb : b < 0 := uEps_neg hε.1
  have ha₁ : -1 ≤ a := (neg_le_neg (ha.trans hU₁)).trans (neg_abs_le a)
  have hSizeB := hSize Ω r φ (Or.inl rfl)
  have hSizeE := hSize ΩE rE φE (Or.inr rfl)
  obtain ⟨hPoint,hEnergy⟩ := hFirst hab ha hW he₁ hSol hSolE
    (fun p hp => by
      obtain ⟨hr,hr',_,hv,_,hO,hF,_,hU,hU',hLog'⟩ := hSizeB p hp
      obtain ⟨hrE,hrE',hvEl,hvE,_,hOE,hFE,_,hUE,hUE',hLogE⟩ := hSizeE p hp
      exact ⟨(le_abs_self _).trans hO,(le_abs_self _).trans hOE,hr',
        (le_abs_self _).trans hrE',hr,hrE,hU',hUE',hv,hvE,
        (by positivity : 0 ≤ |p.1|^(q+2)/S).trans hvEl,
        by simpa only [Q,b,exteriorRectangle,Real.rpow_neg_one,div_eq_mul_inv] using hU,
        by simpa only [Q,b,exteriorRectangle,Real.rpow_neg_one,div_eq_mul_inv] using hUE,
        hF,hFE,hLog',hLogE⟩)
    hLead hR hLog hEdges
  have hC1 (loss : ℝ) (hl : loss = η ∨ loss = 2*η) (p : ℝ × ℝ) (hp : p ∈ Q) :=
    (hEnergy loss hl p hp).2.2.2.2
  have hD2 := hSecond a b W ε hab hb ha₁ hW he (hSmall he₂) Ω r φ ΩE rE φE hSol hSolE
    (fun p hp => by
      obtain ⟨hr,hr',_,hv,hvv,hO,hF,hFF,hU,hU',hLog'⟩ := hSizeB p hp
      obtain ⟨hrE,hrE',_,hvE,hvvE,hOE,hFE,hFFE,hUE,hUE',hLogE⟩ := hSizeE p hp
      exact ⟨⟨by simpa only [div_eq_mul_inv,mul_comm] using hr,hr',
        by simpa only [div_eq_mul_inv,mul_comm] using hrE,hrE',hU',hUE',
        by simpa only [Q,exteriorRectangle,show q+1+1=q+2 by ring] using hv,
        by simpa only [Q,exteriorRectangle,show q+1+1=q+2 by ring] using hvE,
        hvv,hvvE,hF,hFE,hFF,
        by simpa only [Q,exteriorRectangle,Real.rpow_neg_one,div_eq_mul_inv] using hU,
        by simpa only [Q,exteriorRectangle,Real.rpow_neg_one,div_eq_mul_inv] using hUE,
        by simpa only [add_sub_cancel_right] using hO,
        by simpa only [add_sub_cancel_right] using hOE⟩,hLog',hLogE,hFFE⟩)
    (hC1 η (Or.inl rfl)) hPoint
  have hB := hBondi a b W ε hab hb ha₁ hW hε.1.le Ω r φ ΩE rE φE hSol hSolE
    (fun O R F h p hp => by
      obtain ⟨hr,hr',hv,hv',hvv,hO,hF,hFF,hU,hU',_⟩ := hSize O R F h p hp
      exact ⟨hr,hr',hv,hv',hvv,hO,hF,hFF,hU,hU'⟩)
    (hC1 η (Or.inl rfl)) hPoint hD2
  have widen {x C w : ℝ} (hC : C ≤ max (max CB KD) KB) (hw : 0 ≤ w)
      (h : x ≤ C * ε * w) : x ≤ max (max CB KD) KB * ε * w :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hε.1.le) hw)
  refine ⟨?_,hC1,?_⟩
  · intro p hp
    obtain ⟨_,hr,hs⟩ := hD2 p hp
    have hCB' : CB ≤ max (max CB KD) KB := (le_max_left _ _).trans (le_max_left _ _)
    have hKD' : KD ≤ max (max CB KD) KB := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨widen hCB' (by positivity) (hPoint p hp).2.2.2,
      widen hKD' (by positivity) hr,widen hKD' (by positivity) hs⟩
  · intro I u hu R RE J JE V VE γ γE g gE Φ ΦE N NE loss hl v hv
    obtain ⟨hγ,hg,hg',hφ,hN,hN'⟩ := hB u hu loss hl v hv
    have hKB' : KB ≤ max (max CB KD) KB := le_max_right _ _
    exact ⟨fun i hi => widen hKB' (by positivity) (hγ i hi),
      widen hKB' (by positivity [hv.1]) hg,fun j hj => widen hKB' (by positivity) (hg' j hj),
      fun j hj => widen hKB' (by positivity) (hφ j hj),
      widen hKB' (by positivity) hN,widen hKB' (by positivity) hN'⟩

end CriticalCollapse.NonColl
