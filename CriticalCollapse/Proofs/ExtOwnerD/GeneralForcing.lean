module

public import CriticalCollapse.Proofs.Cm232.ScalarMain
public import CriticalCollapse.Proofs.Fb241.Explicit

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P, forcing step:
the Taylor-subtracted scalar of the same classical development satisfies
the source forcing bound. The commuted residual and bottom coefficient
equations are derived from the actual wave equation. No solution on the
opposite side of the ingoing edge or outgoing Taylor datum is required. -/
theorem generalized_forcing_of_log_weights (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b T Λ w δ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    a < b → 0 < T → 0 < w → δ ≤ w →
    let I := Icc a b
    let D := I ×ˢ Icc 0 T
    let c := fun n u => ((partialV D)^[n] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    IsDoubleNullSolution k Λ D Ω r φ → (∀ p ∈ D, 0 < r p) →
    ∀ u ∈ I, ∀ V ∈ Icc 0 T, 0 < |u| → |u| ≤ 1 → V ≤ 1 →
    let P := fun n => ((partialV D)^[n] φ) (u,0)
    let Q := fun n => Cm232.mixedV I D n φ (u,0)
    let U := fun n => partialU D ((partialV D)^[n] (fun q => Real.log (r q))) (u,0)
    let L := fun n => ((partialV D)^[n] (fun q => Real.log (r q))) (u,0)
    let UA := fun n => partialU D ((partialV D)^[n] (fun q => Real.log (r q))) (u,V)
    let VA := fun n => ((partialV D)^[n] (fun q => Real.log (r q))) (u,V)
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |P n| ≤ C*|u|^((n:ℝ)*w)) →
    (∀ n ≤ k, |Q n| ≤ C*|u|^((n:ℝ)*w-1)) →
    (∀ n ≤ k-1, |U n| ≤ C*|u|^((n:ℝ)*w-1)) →
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |L n| ≤ C*|u|^((n:ℝ)*w)) →
    (∀ n ≤ k-1, |UA n| ≤ C*|u|^((n:ℝ)*w-1)) →
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |VA n| ≤ C*|u|^((n:ℝ)*w)) →
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |L n-VA n| ≤ C*V*|u|^((n:ℝ)*w+δ)) →
    (∀ n ≤ k-1, |U n-UA n| ≤ C*V*|u|^((n:ℝ)*w-1+δ)) →
    ∀ i ≤ k-1, |Cm232.renormalizedForcing I D r ψ i (u,V)| ≤
      K*V*|u|^(((i:ℝ)+1)*w+δ-1) := by
  obtain ⟨K,hK,hbound⟩ := Fb241.p52gFb_explicit_sum_of_inputs k C hC
  refine ⟨K,hK,?_⟩
  intro a b T Λ w δ Ω r φ hab hT hw hδ
  dsimp only
  intro hs hr u hu V hV hx hx1 hV1 hP hQ hU hL hUA hVA hDL hDU i hi
  have hk : 2 ≤ k := hs.1
  let I := Icc a b
  let D := I ×ˢ Icc 0 T
  let c := fun n u => ((partialV D)^[n] φ) (u,0)
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  let P := fun n => ((partialV D)^[n] φ) (u,0)
  let Q := fun n => Cm232.mixedV I D n φ (u,0)
  let U := fun n => partialU D ((partialV D)^[n] (fun q => Real.log (r q))) (u,0)
  let L := fun n => ((partialV D)^[n] (fun q => Real.log (r q))) (u,0)
  let UA := fun n => partialU D ((partialV D)^[n] (fun q => Real.log (r q))) (u,V)
  let VA := fun n => ((partialV D)^[n] (fun q => Real.log (r q))) (u,V)
  let W := fun j => V^j/(j.factorial:ℝ)
  have hIn : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc (0:ℝ) T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hc : ∀ n ≤ k, DifferentiableOn ℝ (c n) I := by
    intro n hn s hs'
    exact Cm232.scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc hIn hJn
      hs hr hn (show (s,0) ∈ D from ⟨hs',le_rfl,hT.le⟩)
  have hcoeff : ∀ n < k, 2*Q (n+1)+
      ∑ l ∈ Finset.range (n+1), (n.choose l:ℝ)*
        (Q (n-l)*L (l+1)+P (n+1-l)*U l) = 0 := by
    intro n hn
    exact Cm232.ScalarOnly.background_coefficient_equations ordConnected_Icc ordConnected_Icc
      hIn hJn hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2.1
      (fun p hp => (hs.2.2.2.2.2.2 p hp).1) hr hn
      (show (u,0) ∈ D from ⟨hu,le_rfl,hT.le⟩)
  have hcompact : Cm232.renormalizedForcing I D r ψ i (u,V) =
      -2*(∑ j ∈ Finset.range (k-i), Q (i+1+j)*W j)-
      ∑ l ∈ Finset.range (i+1), (i.choose l:ℝ)*
        (UA l*(∑ j ∈ Finset.range (k-(i-l+1)+1), P (i-l+1+j)*W j)+
          VA (l+1)*(∑ j ∈ Finset.range (k-(i-l)+1), Q (i-l+j)*W j)) := by
    have hh := Cm232.renormalized_residual_taylor ordConnected_Icc ordConnected_Icc
      hIn hJn hs hr c hc (show i+1 ≤ k by have := hs.1; omega) (show (u,V) ∈ D from ⟨hu,hV⟩)
    rw [Cm232.taylorVPart_shifted k _ (show i+1 ≤ k by have := hs.1; omega),
      show k-(i+1)+1 = k-i by omega] at hh
    change Cm232.renormalizedForcing I D r ψ i (u,V) = _ at hh
    rw [hh]
    dsimp only [Q,W,UA,VA,P,c,Cm232.mixedV]
    simp only [div_eq_mul_inv,mul_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [Cm232.taylorVPart_shifted k _ (show i-l+1 ≤ k by have := hs.1; omega),
      Cm232.taylorVPart_shifted k _ (show i-l ≤ k by have := hs.1; omega)]
    simp only [div_eq_mul_inv,mul_assoc]
    rfl
  have hformula := hcompact.trans
    (Cm232.residual_sum_expansion (show i+1 ≤ k by have := hs.1; omega) P Q U L UA VA W hcoeff)
  have hh := hbound i (by have := hs.1; omega) |u| V w δ hx hx1 hV.1 hV1 hw hδ
    P Q U L UA VA hP hQ hU hL hUA hVA hDL hDU
  exact (congrArg abs hformula).le.trans hh

end CriticalCollapse.ExtOwnerD
