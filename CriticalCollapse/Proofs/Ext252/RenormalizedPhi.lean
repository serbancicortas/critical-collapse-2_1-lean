module

public import CriticalCollapse.Proofs.Ext244.Residual

@[expose] public section
namespace CriticalCollapse.Ext252
open Set Cm232

/-- Source L2019–2022: the commutator sum written as the paper writes it,
indexed by `1 ≤ j ≤ i`, agrees with the `waveCommutator`
(Cm232/Commutation, indexed by `j+1` over `range i`). -/
theorem waveCommutator_eq_sum_Icc (I : Set ℝ) (D : Set (ℝ × ℝ))
    (r f : ℝ × ℝ → ℝ) (i : ℕ) (p : ℝ × ℝ) :
    waveCommutator I D r f i p =
      ∑ j ∈ Finset.Icc 1 i, (i.choose j : ℝ) *
        (partialU D ((partialV D)^[j] (fun q => Real.log (r q))) p *
            ((partialV D)^[i-j+1] f) p +
          ((partialV D)^[j+1] (fun q => Real.log (r q))) p * mixedV I D (i-j) f p) := by
  unfold waveCommutator
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm 1 j]

/-- Graph node P:renormalized-phi-lemma (source L2006–2017): for every
`0 ≤ i ≤ k-1`, the renormalized scalar field `ψ_aux` of the auxiliary
solution satisfies the commuted wave equation
`2 ∂u∂V^{i+1}ψ + (∂u r_aux/r_aux) ∂V^{i+1}ψ + (∂V r_aux/r_aux) ∂u∂V^i ψ
  = -∑_{j=1}^i C(i,j) (∂u∂V^j log r_aux ∂V^{i-j+1}ψ + ∂V^{j+1} log r_aux ∂u∂V^{i-j}ψ) + F^i_aux`
with the inhomogeneous term `F^i_aux` (the residual, L2008–2012) bounded by
`V|u|^{(i+2)(c²+1)-1} + ∑_{l≤i} |u|^{(i-l)(c²+1)-1} |∂V^{l+1} log r(u,0) - ∂V^{l+1} log r_aux|
  + ∑_{l≤i} |u|^{(i+1-l)(c²+1)} |∂u∂V^l log r(u,0) - ∂u∂V^l log r_aux|`.
Hypotheses: the background solution on `C_0^-` with the standing estimates
(phi on C0-)–(der r on C0-) (L1833–1842, constant `C_H`), the auxiliary
solution on its relatively open domain with `r_aux > 0`, and the hidden
smallness `V_0 ≤ 1`, `|u_in| ≤ U` (sheet S-F8). The residual
coefficient `K` and the threshold `U` depend only on `(n,k,C_H)` and precede
every endpoint, field and point. Mixed derivatives are the classical
`mixedV` along the horizontal slice of the auxiliary domain. -/
theorem renormalizedPhiLemma
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n^2+1
    ∃ K U : ℝ, 0 < K ∧ 0 < U ∧ U ≤ 1/2 ∧
      ∀ {a b T S Λ : ℝ}, a < b → b < 0 → 0 < T → T ≤ 1 → 0 < S → |a| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let B := Icc a b ×ˢ Icc (-S) 0
      IsDoubleNullSolution k Λ B Ω r φ →
      (∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
      (∀ u ∈ Icc a b, ∀ j ≤ k,
        |mixedV (Icc a b) B j φ (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
      (∀ u ∈ Icc a b, |r (u,0)+u/2| ≤ C_H*|u|^(w+1)) →
      (∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV B)^[j] r) (u,0)| ≤ C_H*|u|^((j:ℝ)*w+1)) →
      (∀ u ∈ Icc a b, ∀ j ≤ k-1,
        |partialU B ((partialV B)^[j] r) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
      ∀ {D : Set (ℝ × ℝ)} (Ωa ra φa : ℝ × ℝ → ℝ),
      (∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 T)) →
      IsDoubleNullSolution k Λ D Ωa ra φa →
      (∀ p ∈ D, 0 < ra p) →
      ∀ i : ℕ, i+1 ≤ k → ∀ p ∈ D,
      let I := {u | (u,p.2) ∈ D}
      let ψ := Ren227.renormalizedScalarField k B φ φa
      let F := renormalizedForcing I D ra ψ i
      (2 * mixedV I D (i+1) ψ p + partialU D ra p / ra p * ((partialV D)^[i+1] ψ) p +
          partialV D ra p / ra p * mixedV I D i ψ p =
        -(∑ j ∈ Finset.Icc 1 i, (i.choose j : ℝ) *
            (partialU D ((partialV D)^[j] (fun q => Real.log (ra q))) p *
                ((partialV D)^[i-j+1] ψ) p +
              ((partialV D)^[j+1] (fun q => Real.log (ra q))) p * mixedV I D (i-j) ψ p)) +
          F p) ∧
      |F p| ≤
      K*(p.2*|p.1|^(((i:ℝ)+2)*w-1) +
        (∑ l ∈ Finset.range (i+1), |p.1|^(((i-l:ℕ):ℝ)*w-1)*
          |((partialV B)^[l+1] (fun q => Real.log (r q))) (p.1,0)-
            ((partialV D)^[l+1] (fun q => Real.log (ra q))) p|) +
        ∑ l ∈ Finset.range (i+1), |p.1|^(((i+1-l:ℕ):ℝ)*w)*
          |partialU B ((partialV B)^[l] (fun q => Real.log (r q))) (p.1,0)-
            partialU D ((partialV D)^[l] (fun q => Real.log (ra q))) p|) := by
  dsimp only
  obtain ⟨K,U,hK,hU,hU1,hbound⟩ := Ext244.renormalizedPhiLemma_residualBound n k hn hk C_H hCH
  refine ⟨K,U,hK,hU,hU1,?_⟩
  intro a b T S Λ hab hb hT hT1 hS haU Ω r φ hbg hP hQ h5 h8 h9 D Ωa ra φa hrel ha hra i hi p hp
  refine ⟨?_,hbound hab hb hT hT1 hS haU Ω r φ hbg hP hQ h5 h8 h9 Ωa ra φa hrel ha hra i hi p hp⟩
  rw [renormalizedForcing, waveCommutator_eq_sum_Icc]
  ring

end CriticalCollapse.Ext252
