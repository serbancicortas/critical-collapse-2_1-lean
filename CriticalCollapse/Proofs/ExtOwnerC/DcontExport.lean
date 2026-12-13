module

public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceContinuity
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyJets
public import CriticalCollapse.Proofs.P51x289.Family
public import CriticalCollapse.Proofs.P51x289.Restriction

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P5IMP-DCONT: all
four global half bounds from the COMPLETE DA1–DA4 and PSI conclusions.
The zero normal jets are derived from the actual source family with the
landed all-order characteristic transport theorem.
PSI retains the integrating factor, outgoing zero data and radius collar,
as well as its quantitative bound, on every original auxiliary domain.
The actual top linear bound, all quotient continuity and the finite
moving-maximum argument are proved internally. -/
theorem p5impDcont_of_inputs (n k : ℕ) (Λ κ C_H C_ψ K₃ K₄ C_d : ℝ)
    (a δ ε T χ δ₁ η₁ η₂ η₃ η₄ : ℝ)
    (hCψ : 0 ≤ C_ψ) (hδ₁ : 0 ≤ δ₁)
    (hδ : 0 < δ) (hδε : δ < ε) (hεin : ε < -a) (ha1 : |a| ≤ 1) (hT : 0 < T)
    (B : ExteriorBackground k n Λ κ C_H a) (F : ExteriorAuxiliaryFamily B T) :
    let w := Elem.b0c n^2+1
    let D := exteriorAux a ε T
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let R := fun p => F.radius δ p-F.radius ε p
    let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    (hP53GPSI : ∀ σ : ℝ, 0 < σ → σ < -a →
      let E := exteriorAux a σ T
      let g := fun p => ((partialV E)^[k] (F.scalar σ)) p-((partialV B.domain)^[k] B.scalar) (p.1,0)
      (∀ p ∈ E, |g p| ≤ C_ψ*p.2*|p.1|^((k:ℝ)*w+δ₁)) ∧
      (∀ p ∈ E,
        (2/Real.sqrt (F.radius σ p))*derivWithin
          (fun u => Real.sqrt (F.radius σ (u,p.2))*g (u,p.2)) (Icc a (-σ)) p.1 =
        2*derivWithin (fun u => g (u,p.2)) (Icc a (-σ)) p.1+
          (partialU E (F.radius σ) p/F.radius σ p)*g p) ∧
      (∀ V ∈ Icc 0 T, g (-σ,V) = 0) ∧
      (∀ p ∈ E, |p.1|/4 ≤ F.radius σ p)) →
    (hP5IMPDA1 : C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁)) →
    (hP5IMPDA2 : C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂)) →
    (hP5IMPDA3 : (∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        incomingDifferenceEnergy D Φ a ε i u V ≤ K₃*ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)*(|u|^η₄+|u|^w)) ∧
      (C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃))) →
    (hP5IMPDA4 : (∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        outgoingDifferenceEnergy D Φ ε i u V ≤ K₄*ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) ∧
      (C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄))) →
    (C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) := by
  dsimp only
  intro hPSI hDA1 hDA2 hDA3 hDA4 hSM
  have hzero := exteriorAuxiliaryFamily_differenceJets B F hδ hδε hεin hT
  have hε : 0 < ε := hδ.trans hδε
  have ha : a < -ε := by linarith
  have hδin : δ < -a := hδε.trans hεin
  let D := exteriorAux a ε T
  let E := exteriorAux a δ T
  let Φ := fun p => F.scalar δ p-F.scalar ε p
  let w := Elem.b0c n^2+1
  have hsub : D ⊆ E := fun p hp => ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hεsol := F.solution ε hε hεin
  have hδsol := F.solution δ hδ hδin
  have hsδ := Model2.isDoubleNullSolution_mono hδsol hsub hεsol.2.1
  have hrδ : ∀ p ∈ D, 0 < F.radius δ p := fun p hp => F.radius_pos δ hδ hδin p (hsub hp)
  have hrε := F.radius_pos ε hε hεin
  have hTop : ∀ p ∈ D, |((partialV D)^[k] Φ) p| ≤ (2*C_ψ)*p.2 := by
    intro p hp
    have hu0 : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hε)
    have hx : 0 < |p.1| := abs_pos.mpr hu0.ne
    have hx1 : |p.1| ≤ 1 := by
      rw [abs_of_neg hu0,abs_of_neg (ha.trans (neg_neg_of_pos hε))] at *
      linarith only [hp.1.1,ha1]
    have hs : 0 ≤ (k:ℝ)*w+δ₁ := by dsimp [w]; positivity
    have hpow : |p.1|^((k:ℝ)*w+δ₁) ≤ 1 := Real.rpow_le_one hx.le hx1 hs
    have h1 := (hPSI δ hδ hδin).1 p (hsub hp)
    have h2 := (hPSI ε hε hεin).1 p hp
    have hW : C_ψ*p.2*|p.1|^((k:ℝ)*w+δ₁) ≤ C_ψ*p.2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (mul_nonneg hCψ hp.2.1)
    have h1' := h1.trans hW
    have h2' := h2.trans hW
    rw [Cm232.normal_sub hεsol.2.1 k hsδ.2.2.2.2.1 hεsol.2.2.2.2.1 hp]
    dsimp only
    rw [normal_subset hsub hεsol.2.1 hδsol.2.1 k hδsol.2.2.2.2.1 hp]
    have hh := abs_sub
      (((partialV E)^[k] (F.scalar δ)) p-((partialV B.domain)^[k] B.scalar) (p.1,0))
      (((partialV D)^[k] (F.scalar ε)) p-((partialV B.domain)^[k] B.scalar) (p.1,0))
    have he : (((partialV E)^[k] (F.scalar δ)) p-((partialV B.domain)^[k] B.scalar) (p.1,0))-
        (((partialV D)^[k] (F.scalar ε)) p-((partialV B.domain)^[k] B.scalar) (p.1,0)) =
        ((partialV E)^[k] (F.scalar δ)) p-((partialV D)^[k] (F.scalar ε)) p := by ring
    rw [he] at hh
    nlinarith only [hh,h1',h2']
  apply difference_bootstrap_of_improvement_and_top_bound hε ha hT
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCψ) hsδ hεsol hrδ hrε hzero hTop
  intro c hc t ht hboot u hu V hV i hi
  exact ⟨hDA1 hSM c hc t ht hboot u hu V hV i hi,
    hDA2 hSM c hc t ht hboot u hu V hV i hi,
    hDA3.2 hSM c hc t ht hboot u hu V hV i hi,
    hDA4.2 hSM c hc t ht hboot u hu V hV i hi⟩

end CriticalCollapse.ExtOwnerC
