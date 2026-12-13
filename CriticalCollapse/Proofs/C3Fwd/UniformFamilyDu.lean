module

public import CriticalCollapse.Proofs.C3Fwd.UniformMixed
public import CriticalCollapse.Proofs.ExtOwnerC.DuFromBootstrap

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set P51x289 ExtOwnerC

/-- Graph node P53G-DTOP, actual-family mixed estimate (P52-GAPS
L219–225): a single coefficient works for all admissible difference
exponents. Full bootstrap clauses are kept in the analytic interface. -/
theorem p53g_family_du_uniform
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H C_PRE : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) (hPRE : 0 ≤ C_PRE)
    :
    ∃ C U Vstar : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ η₁ η₂ η₃ η₄ : ℝ, η₄ ≤ Elem.b0c n^2+1+η₁ →
    ∀ a σ ε T χ : ℝ, 0 < σ → σ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar σ p-F.scalar ε p
    let R := fun p => F.radius σ p-F.radius ε p
    let L := fun p => F.lapse σ p-F.lapse ε p
    let Λℓ := fun p => Real.log (F.lapse σ p)-Real.log (F.lapse ε p)
    (hDifferenceBootstrap : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] (Cm232.differenceForcing D (F.radius σ) (F.radius ε) (F.scalar ε))) (u,V)| ≤
        C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |partialU D ((partialV D)^[i] Φ) (u,V)| ≤ C*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄-1) := by
  obtain ⟨L,U,Vstar,hL,hU,hU1,hV,hV1,hlogs⟩ :=
    exteriorAuxiliaryFamily_commonLogRadiusBounds n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨C,hC,hdu⟩ := p53g_mixed_pointwise_uniform k (Elem.b0c n^2+1) L C_PRE
    (by positivity) hL.le hPRE
  refine ⟨C,U,Vstar,hC,hU,hU1,hV,hV1,?_⟩
  intro η₁ η₂ η₃ η₄ hη a σ ε T χ hσ hσε hεin haU hT hTV B F
  dsimp only
  intro hBoot
  have hε : 0 < ε := hσ.trans hσε
  have ha : a < -ε := by linarith
  have hsσ := F.solution σ hσ (hσε.trans hεin)
  have hsε := F.solution ε hε hεin
  have hsub : exteriorAux a ε T ⊆ exteriorAux a σ T :=
    fun p hp => ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hlog := hlogs a σ ε T hσ hσε hεin haU hT hTV B F
  have hz := exteriorAuxiliaryFamily_differenceJets B F hσ hσε hεin hT
  exact hdu η₁ η₄ hη a ε T Λ χ (F.lapse σ) (F.radius σ) (F.scalar σ)
    (F.lapse ε) (F.radius ε) (F.scalar ε) hε ha ((haU.trans hU1).trans (by norm_num)) hT
    (hTV.trans hV1) (Model2.isDoubleNullSolution_mono hsσ hsub hsε.2.1) hsε
    (fun p hp => F.radius_pos σ hσ (hσε.trans hεin) p (hsub hp))
    (F.radius_pos ε hε hεin) (fun u hu j hj => (hz u hu).1 j hj)
    (fun u hu V hV => hlog.2 (u,V) ⟨hu,hV⟩)
    (fun u hu V hV i hi => (hBoot u hu V hV i hi).2.2.2.1)
    (fun u hu V hV i hi => (hBoot u hu V hV i hi).2.2.2.2.2.2.2)


end CriticalCollapse.C3Fwd
