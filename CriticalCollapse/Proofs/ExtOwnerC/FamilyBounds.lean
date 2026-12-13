module

public import CriticalCollapse.Proofs.ExtOwnerC.FamilyScalar
public import CriticalCollapse.Proofs.ExtOwnerB.TopLapse
public import CriticalCollapse.Proofs.ExtOwnerB.TopRadius

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Graph node P51E3-BASE, auxiliary-estimate assembly
(main-2026-12-04.tex L2062–2072,L2131–2161): all preliminary,
scalar, top-lapse and top-radius bounds for the same actual family follow
from the complete bootstrap-closure conclusion. Every earlier analytic
predecessor is instantiated within the proof. The coefficients precede
the domains, family and bootstrap exponents. -/
theorem exteriorAuxiliaryFamily_bounds_of_bootstrap
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ A C L R U : ℝ, 0 < A ∧ 0 < C ∧ 0 < L ∧ 0 < R ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ a ε T Cw δ₁ δ₂ : ℝ, 0 < ε → ε < -a → |a| ≤ U →
    0 < T → T ≤ 1 → 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let w := Elem.b0c n^2+1
    let D := exteriorAux a ε T
    let ψ := Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)
    (hBootstrapClosure : D ⊆ D ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing (Icc a (-ε)) D (F.radius ε) ψ i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) →
    (∀ p ∈ D,
      |partialV D (F.radius ε) p-(κ/2)*|p.1|^(w+1)| ≤ A*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      |F.radius ε p+p.1/2| ≤ A*|p.1|^(w+1) ∧
      |p.1|/4 ≤ F.radius ε p ∧ F.radius ε p ≤ |p.1| ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) p| ≤ A*|p.1|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] (F.radius ε)) p-((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          A*p.2*|p.1|^(((i:ℝ)+1)*w+1)) ∧
      (A⁻¹*|p.1|^(w-1) ≤ F.lapse ε p ∧ F.lapse ε p ≤ A*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j+1 ≤ k →
        |((partialV D)^[j] (fun q => Real.log (F.lapse ε q))) p| ≤ A*|p.1|^((j:ℝ)*w)) ∧
      |partialU D (F.radius ε) p+1/2| ≤ A*|p.1|^w ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU D ((partialV D)^[i] (F.radius ε)) p-
          partialU B.domain ((partialV B.domain)^[i] B.radius) (p.1,0)| ≤ A*p.2*|p.1|^(((i:ℝ)+1)*w)) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |Cm232.renormalizedForcing (Icc a (-ε)) D (F.radius ε)
          (Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)) i p| ≤
          A*p.2*|p.1|^(((i:ℝ)+1)*w+δ₁-1))) ∧
    (∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] (F.scalar ε)) p-((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
        C*p.2*|p.1|^(((i:ℝ)+1)*w) ∧
      |partialU D ((partialV D)^[i] (F.scalar ε)) p-
        partialU B.domain ((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
          C*p.2*|p.1|^(((i:ℝ)+1)*w-1)) ∧
    (∀ p ∈ D,
      |2*Cm232.mixedV (Icc a (-ε)) D k (F.scalar ε) p+
        partialU D (F.radius ε) p/F.radius ε p*((partialV D)^[k] (F.scalar ε)) p| ≤
          C*|p.1|^((k:ℝ)*w-1) ∧
      |((partialV D)^[k] (F.scalar ε)) p| ≤ C*|p.1|^((k:ℝ)*w)) ∧
    (∀ p ∈ D, |((partialV D)^[k] (fun q => Real.log (F.lapse ε q))) p| ≤ L*|p.1|^((k:ℝ)*w)) ∧
    (∀ p ∈ D, |((partialV D)^[k+1] (F.radius ε)) p| ≤ R*|p.1|^(((k:ℝ)+1)*w+1)) := by
  obtain ⟨A,U,hA,hU,hU1,hpre⟩ := exteriorAuxiliaryFamily_preliminary_of_bootstrap n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨C,hC,hscalar⟩ := exteriorAuxiliaryFamily_scalar_of_preliminary n k C_H A (by linarith) hA.le
  obtain ⟨L,hL,htl⟩ := ExtOwnerB.p52gTl_of_inputs n k Λ κ C_H A C C C (by linarith) hC.le hC.le hC.le
  obtain ⟨R,hR,htr⟩ := ExtOwnerB.p52gTr_of_inputs n k Λ κ C_H A C C L (by linarith) hC.le hC.le
  refine ⟨A,C,L,R,U,hA,hC,hL,hR,hU,hU1,?_⟩
  intro a ε T Cw δ₁ δ₂ hε hεin haU hT hT1 hδ₁ hδ₁₂ hδ₂ B F
  dsimp only
  intro hClosure
  have hk := B.solution.1
  have ha : a < -ε := by linarith
  have ha1 : |a| ≤ 1 := (haU.trans hU1).trans (by norm_num)
  have hp := hpre a ε T Cw δ₁ δ₂ hε hεin haU hT hT1 hδ₁ hδ₁₂ hδ₂ B F hClosure
  have hsc := hscalar Λ κ a ε T Cw δ₁ δ₂ hε hεin ha1 hT hT1 B F hClosure hp
  let D := exteriorAux a ε T
  let w := Elem.b0c n^2+1
  have hin (u : ℝ) (hu : u ∈ Icc a (-ε)) : u ∈ Ico a 0 :=
    ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
  have h3 := fun u hu j hj hjk => B.h3 u (hin u hu) j hj hjk
  have h4 : ∀ u ∈ Icc a (-ε), ∀ j ≤ k-1,
      |partialU B.domain ((partialV B.domain)^[j] B.scalar) (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1) := by
    intro u hu j hj
    by_cases hj0 : j = 0
    · subst j
      simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_sub,Real.rpow_neg_one]
        using (B.h2 u (hin u hu)).2
    · rw [← mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico a 0) j
        (B.solution.2.2.2.2.1.of_le (by exact_mod_cast (by omega : j+1 ≤ k))) (hin u hu) B.cone]
      exact B.h4 u (hin u hu) j (by omega) (by omega)
  have h12 := fun u hu j hj hjk => B.h12 u (hin u hu) j hj hjk
  have hout : ∀ V ∈ Icc 0 T, Real.log (F.lapse ε (-ε,V)) =
      Ode.taylorPoly k (fun j => ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (-ε,0)) V := by
    intro V hV
    rw [F.outgoing_lapse ε hε hεin V hV]
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  have hpa : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |partialV D (F.radius ε) (u,V)-(κ/2)*|u|^(w+1)| ≤ A*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
      |F.radius ε (u,V)+u/2| ≤ A*|u|^(w+1) ∧
      |u|/4 ≤ F.radius ε (u,V) ∧ F.radius ε (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] (F.radius ε)) (u,V)| ≤ A*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] (F.radius ε)) (u,V)-((partialV B.domain)^[i] B.radius) (u,0)| ≤ A*V*|u|^(((i:ℝ)+1)*w+1)) ∧
      (A⁻¹*|u|^(w-1) ≤ F.lapse ε (u,V) ∧ F.lapse ε (u,V) ≤ A*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 → |((partialV D)^[j] (fun p => Real.log (F.lapse ε p))) (u,V)| ≤ A*|u|^((j:ℝ)*w)) ∧
      |partialU D (F.radius ε) (u,V)+1/2| ≤ A*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] (F.radius ε)) (u,V)-partialU B.domain ((partialV B.domain)^[i] B.radius) (u,0)| ≤ A*V*|u|^(((i:ℝ)+1)*w)) := by
    intro u hu V hV
    obtain ⟨h7,h5,hl,hr,hj,h10,h12,h6,hm,_⟩ := hp (u,V) ⟨hu,hV⟩
    exact ⟨h7,h5,hl,hr,fun i hi => hj i (by omega),h10,fun j hj hjk => h12 j hj (by omega),h6,fun i hi => hm i (by omega)⟩
  have hlow := fun u hu V hV i (hi : i ≤ k-1) => (hsc.1 (u,V) ⟨hu,hV⟩ i (by omega)).1
  have hdu := fun u hu V hV i (hi : i ≤ k-1) => (hsc.1 (u,V) ⟨hu,hV⟩ i (by omega)).2
  have htop := fun u hu V hV => hsc.2 (u,V) ⟨hu,hV⟩
  have hTL := htl a ε T B.domain B.lapse B.radius B.scalar (F.lapse ε) (F.radius ε) (F.scalar ε)
    hε ha ha1 hT hT1 (F.solution ε hε hεin) h3 h4 h12 hout hpa hlow hdu htop
  have hTR := htr a ε T B.domain B.radius B.scalar (F.lapse ε) (F.radius ε) (F.scalar ε)
    hε ha ha1 hT hT1 (F.solution ε hε hεin) h3 hpa hlow htop hTL
  exact ⟨hp,hsc.1,hsc.2,fun p hp => hTL p.1 hp.1 p.2 hp.2,fun p hp => hTR p.1 hp.1 p.2 hp.2⟩

end CriticalCollapse.ExtOwnerC
