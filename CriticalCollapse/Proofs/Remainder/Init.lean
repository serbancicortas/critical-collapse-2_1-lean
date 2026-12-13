module

public import CriticalCollapse.Proofs.Remainder.InitFixed

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- Graph node R1F-INIT (REGION-I-FOURTH L58–60,L296–306):
all four native product jets on C and the actual third transformed
scalar-product jet there. The single constant is chosen from n and |Λ|
before c, and therefore covers both signs with c²=(2n-1)/(2n).
The derivative at C is the one-sided derivative within its closed
fixed-u slice. -/
theorem r1fInit (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ C > 0, ∀ c : ℝ, ∀ (hc₁ : 3/4 ≤ c^2) (hc₂ : c^2 < 1),
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
      ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω r φ → HasCenterData R (phiCenterLog c) Ω r φ →
        ∀ u ∈ Ico uIn 0,
          (∀ k ≤ 3,
            |((partialV R)^[k] (fun q => Real.sqrt (r q)*partialV R φ q)) (u,vCurve c Λ u)| ≤
              C*|vCurve c Λ u|^(-(1/2:ℝ)-(k:ℝ))) ∧
          let t := vCurve c Λ u
          let I := Icc (B0.b0Vchart n ((u+t)/2)) (B0.b0Vchart n t)
          |iteratedDerivWithin 3
            (fun V => Real.sqrt (r (u,-(V^(2*n))))*
              derivWithin (fun W => φ (u,-(W^(2*n)))) I V) I (B0.b0Vchart n t)| ≤
                C*|B0.b0Vchart n t|^((n:ℝ)-4) := by
  have hc := (Elem.b0Par_c_sq_mem n hn).2 (Elem.b0Par_c_sq_mem n hn).1
  have hcneg₁ : 3/4 ≤ (-Elem.b0c n)^2 := by simpa using hc.1
  have hcneg₂ : (-Elem.b0c n)^2 < 1 := by simpa using hc.2
  obtain ⟨Cp,hCp,HP⟩ := r1fInit_fixedC n hn Λ hΛ (Elem.b0c n) hc.1 hc.2
  obtain ⟨Cm,hCm,HM⟩ := r1fInit_fixedC n hn Λ hΛ (-Elem.b0c n) hcneg₁ hcneg₂
  refine ⟨Cp+Cm,by positivity,?_⟩
  intro c hc₁ hc₂ heq
  have hsq : c^2 = (Elem.b0c n)^2 := heq.trans (Elem.b0c_sq_eq n hn).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hcp | hcm
  · subst c
    intro U_F uIn huIn R Ω r φ hs hd u hu
    obtain ⟨hN,hV⟩ := HP uIn huIn Ω r φ hs hd u hu
    refine ⟨fun k hk => (hN k hk).trans
      (mul_le_mul_of_nonneg_right (show Cp ≤ Cp+Cm by linarith) (by positivity)),?_⟩
    exact hV.trans (mul_le_mul_of_nonneg_right (show Cp ≤ Cp+Cm by linarith) (by positivity))
  · subst c
    intro U_F uIn huIn R Ω r φ hs hd u hu
    obtain ⟨hN,hV⟩ := HM uIn huIn Ω r φ hs hd u hu
    refine ⟨fun k hk => (hN k hk).trans
      (mul_le_mul_of_nonneg_right (show Cm ≤ Cp+Cm by linarith) (by positivity)),?_⟩
    exact hV.trans (mul_le_mul_of_nonneg_right (show Cm ≤ Cp+Cm by linarith) (by positivity))

end CriticalCollapse.Remainder
