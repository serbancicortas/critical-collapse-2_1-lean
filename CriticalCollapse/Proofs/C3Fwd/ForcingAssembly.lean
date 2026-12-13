module

public import CriticalCollapse.Proofs.C3Fwd.NormalCoefficients
public import CriticalCollapse.Proofs.C3Fwd.NormalForcing

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, complete DF analytic assembly
(P52-GAPS L200–204): actual relative radius and tangential-radius
jet differences imply the bound for the source difference forcing.
The quotient telescopes, powers, commutations and all Leibniz terms
are proved internally. A single coefficient precedes every field,
domain, family parameter and weight exponent. -/
theorem p53gDpre_forcing_from_radius_bounds (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D → D ⊆ closure (interior D) →
      ∀ rδ rε φε : ℝ × ℝ → ℝ,
      ContDiffOn ℝ (k+1:ℕ) rδ D → ContDiffOn ℝ (k+1:ℕ) rε D →
      ContDiffOn ℝ k φε D →
      (∀ p ∈ D, 0 < rδ p) → (∀ p ∈ D, 0 < rε p) →
      ∀ (J : Set ℝ), UniqueDiffOn ℝ J → ∀ u V x ε χ w η : ℝ,
      (∀ v ∈ J, (u,v) ∈ D) → V ∈ J → 0 < x → 0 < ε → 0 ≤ V →
      x/4 ≤ rδ (u,V) → x/4 ≤ rε (u,V) →
      (∀ j ≤ k, |((partialV D)^[j] rδ) (u,V)| ≤ C*x^((j:ℝ)*w+1)) →
      (∀ j ≤ k, |((partialV D)^[j] rε) (u,V)| ≤ C*x^((j:ℝ)*w+1)) →
      (∀ j ≤ k,
        |((partialV D)^[j] rδ) (u,V)-((partialV D)^[j] rε) (u,V)| ≤
          C*ε^χ*V*x^((j:ℝ)*w+1+η)) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] rδ) (u,V)| ≤ C*x^((j:ℝ)*w)) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] rε) (u,V)| ≤ C*x^((j:ℝ)*w)) →
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] rδ) (u,V)-partialU D ((partialV D)^[j] rε) (u,V)| ≤
          C*ε^χ*V*x^((j:ℝ)*w+η)) →
      (∀ j : ℕ, j+1 ≤ k →
        |((partialV D)^[j+1] φε) (u,V)| ≤ C*x^(((j:ℝ)+1)*w)) →
      (∀ j : ℕ, j+1 ≤ k →
        |partialU D ((partialV D)^[j] φε) (u,V)| ≤ C*x^((j:ℝ)*w-1)) →
      ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) (u,V)| ≤
          K*ε^χ*V*x^(((i:ℝ)+1)*w+η-1) := by
  obtain ⟨A,hA,hcoeff⟩ := p53gDpre_normal_coefficient_differences k C hC
  refine ⟨(2:ℝ)^k*C*A,by positivity,?_⟩
  intro D hD hcl rδ rε φε hrδ hrε hφ hpδ hpε J hJ u V x ε χ w η
    htrace hV hx hε hV0 hloδ hloε hrbδ hrbε hdR hubδ hubε hdU hφb hφub
  have hpow (j : ℕ) : (x^w)^j=x^((j:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    ring
  have hscale (B p : ℝ) (j : ℕ) : B*x^p*(x^w)^j=B*x^((j:ℝ)*w+p) := by
    rw [hpow,Real.rpow_add hx]
    ring
  have hRδ : ∀ j ≤ k, |((partialV D)^[j] rδ) (u,V)| ≤ C*x*(x^w)^j := by
    intro j hj
    have he := hscale C 1 j
    rw [Real.rpow_one] at he
    rw [he]
    exact hrbδ j hj
  have hRε : ∀ j ≤ k, |((partialV D)^[j] rε) (u,V)| ≤ C*x*(x^w)^j := by
    intro j hj
    have he := hscale C 1 j
    rw [Real.rpow_one] at he
    rw [he]
    exact hrbε j hj
  have hRd : ∀ j ≤ k,
      |((partialV D)^[j] rδ) (u,V)-((partialV D)^[j] rε) (u,V)| ≤
        C*(ε^χ*V*x^η)*x*(x^w)^j := by
    intro j hj
    convert hdR j hj using 1
    rw [hpow,Real.rpow_add hx,Real.rpow_add hx,Real.rpow_one]
    ring
  have hUd : ∀ j ≤ k-1,
      |partialU D ((partialV D)^[j] rδ) (u,V)-partialU D ((partialV D)^[j] rε) (u,V)| ≤
        C*(ε^χ*V*x^η)*(x^w)^j := by
    intro j hj
    convert hdU j hj using 1
    rw [hpow,Real.rpow_add hx]
    ring
  obtain ⟨hda,hdb⟩ := hcoeff D hD hcl rδ rε hrδ hrε hpδ hpε J hJ
    u V x (x^w) (ε^χ*V*x^η) htrace hV hx (by positivity) (by positivity)
    hloδ hloε hRδ hRε hRd
    (by intro j hj; rw [hpow]; exact hubδ j hj)
    (by intro j hj; rw [hpow]; exact hubε j hj) hUd
  have hda' : ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j] (fun p => partialU D rε p/rε p-partialU D rδ p/rδ p)) (u,V)| ≤
        A*ε^χ*V*x^((j:ℝ)*w-1+η) := by
    intro j hj
    have hh := hda j (by omega)
    convert hh using 1
    rw [hpow,show (j:ℝ)*w-1+η=((j:ℝ)*w+η)-1 by ring,
      Real.rpow_sub hx,Real.rpow_one,Real.rpow_add hx]
    ring
  have hdb' : ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j] (fun p => partialV D rε p/rε p-partialV D rδ p/rδ p)) (u,V)| ≤
        A*ε^χ*V*x^(((j:ℝ)+1)*w+η) := by
    intro j hj
    have hh := hdb j hj
    convert hh using 1
    rw [hpow]
    simp only [Nat.cast_add,Nat.cast_one]
    rw [Real.rpow_add hx]
    ring
  intro i hi
  exact p53gDpre_forcing_normal hD hcl hrδ hrε hφ hpδ hpε hJ htrace hV hx
    (by linarith : 0 ≤ C) hA.le hε hV0 hφb hφub hda' hdb' i hi

end CriticalCollapse.C3Fwd
