module

public import CriticalCollapse.Proofs.C3Fwd.RadiusEvolution

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DHO, source top-radius weights (P52-GAPS L239–243):
the original equations and the physical auxiliary/difference rates give
the actual highest normal radius difference with the source exponent.
All relative-scale comparisons and Raychaudhuri commutations are internal.
This is the radius half of the source-rate analytic assembly. -/
theorem p53gDho_radius_from_source_rates
    {n : ℕ} {Λ u T V x ε χ w η₁ η₂ η₄ B : ℝ}
    {D : Set (ℝ × ℝ)} {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hV : V ∈ Icc 0 T) (hV1 : V ≤ 1)
    (hδ : IsDoubleNullSolution (n+1) Λ D Ωδ rδ φδ)
    (hε : IsDoubleNullSolution (n+1) Λ D Ωε rε φε)
    (htrace : ∀ v ∈ Icc 0 T, (u,v) ∈ D)
    (hB : 1 ≤ B) (hx : 0 < x) (hx1 : x ≤ 1) (hε0 : 0 < ε)
    (hη₁ : 0 ≤ η₁+χ) (hη₂ : 0 ≤ η₂+χ) (hη₄ : 0 ≤ η₄+χ)
    (hw : 0 ≤ w)
    (hld : ∀ j ≤ n, |((partialV D)^[j+1] (fun p => Real.log (Ωδ p))) (u,V)| ≤ B*x^(((j:ℝ)+1)*w))
    (hle : ∀ j ≤ n, |((partialV D)^[j+1] (fun p => Real.log (Ωε p))) (u,V)| ≤ B*x^(((j:ℝ)+1)*w))
    (hrd : ∀ j ≤ n+1, |((partialV D)^[j] rδ) (u,V)| ≤ B*x^((j:ℝ)*w+1))
    (hre : ∀ j ≤ n+1, |((partialV D)^[j] rε) (u,V)| ≤ B*x^((j:ℝ)*w+1))
    (hpd : ∀ j ≤ n, |((partialV D)^[j+1] φδ) (u,V)| ≤ B*x^(((j:ℝ)+1)*w))
    (hpe : ∀ j ≤ n, |((partialV D)^[j+1] φε) (u,V)| ≤ B*x^(((j:ℝ)+1)*w))
    (hLogLow : ∀ j ≤ n,
      |((partialV D)^[j] (fun p => Real.log (Ωδ p))) (u,V)-
        ((partialV D)^[j] (fun p => Real.log (Ωε p))) (u,V)| ≤ ε^χ*V*x^((j:ℝ)*w+η₂))
    (hLogTop : |((partialV D)^[n+1] (fun p => Real.log (Ωδ p))) (u,V)-
      ((partialV D)^[n+1] (fun p => Real.log (Ωε p))) (u,V)| ≤ B*ε^χ*x^(((n:ℝ)+1)*w-χ))
    (hRadiusLow : ∀ j ≤ n,
      |((partialV D)^[j] rδ) (u,V)-((partialV D)^[j] rε) (u,V)| ≤
        B*ε^χ*V^2*x^(((j:ℝ)+1)*w+1+η₁))
    (hRadiusTop : |((partialV D)^[n+1] rδ) (u,V)-((partialV D)^[n+1] rε) (u,V)| ≤
      ε^χ*V*x^(((n:ℝ)+1)*w+1+η₁))
    (hScalarLow : ∀ j ≤ n,
      |((partialV D)^[j] φδ) (u,V)-((partialV D)^[j] φε) (u,V)| ≤
        B*ε^χ*V^(3/2:ℝ)*x^((j:ℝ)*w+η₄))
    (hScalarTop : |((partialV D)^[n+1] φδ) (u,V)-((partialV D)^[n+1] φε) (u,V)| ≤
      B*ε^χ*V*x^(((n:ℝ)+1)*w+η₁)) :
    |((partialV D)^[n+2] (fun p => rδ p-rε p)) (u,V)| ≤
      ((2:ℝ)^(n+1)*(B^2+B*((2:ℝ)^(n+1)*B^2)))*ε^χ*x^(((n:ℝ)+2)*w+1-χ) := by
  have hB0 : 0 ≤ B := by linarith
  have power (j : ℕ) : (x^w)^j=x^((j:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1 <;> ring
  have scale (a : ℝ) (j : ℕ) : x^a*(x^w)^j=x^((j:ℝ)*w+a) := by
    rw [power,← Real.rpow_add hx]
    congr 1 <;> ring
  have vs (j : ℕ) : B*x^w*(x^w)^j=B*x^(((j:ℝ)+1)*w) := by
    rw [mul_assoc,scale]
    congr 2 <;> ring
  have rs (j : ℕ) : B*x*(x^w)^j=B*x^((j:ℝ)*w+1) := by
    have hh := scale 1 j
    rw [Real.rpow_one] at hh
    rw [mul_assoc,hh]
  have rdscale (C : ℝ) (j : ℕ) :
      C*(ε^χ*x^(-χ))*x*(x^w)^j=C*ε^χ*x^((j:ℝ)*w+1-χ) := by
    rw [power]
    calc
      _ = C*ε^χ*(x^(-χ)*x^(1:ℝ)*x^((j:ℝ)*w)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hx,← Real.rpow_add hx]; congr 2 <;> ring
  have vdscale (j : ℕ) : B*(ε^χ*x^(-χ))*x^w*(x^w)^j=B*ε^χ*x^(((j:ℝ)+1)*w-χ) := by
    rw [power]
    calc
      _ = B*ε^χ*(x^(-χ)*x^w*x^((j:ℝ)*w)) := by ring
      _ = _ := by rw [← Real.rpow_add hx,← Real.rpow_add hx]; congr 2 <;> ring
  have compare (b g p q : ℝ) (hb : 0 ≤ b) (hbB : b ≤ B) (hg : 0 ≤ g) (hg1 : g ≤ 1)
      (hpq : p ≤ q) : b*ε^χ*g*x^q ≤ B*ε^χ*x^p := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hx hx1 hpq
    calc
      _ ≤ B*ε^χ*1*x^p := by gcongr
      _ = _ := by ring
  have hb := p53gDho_radius_from_equations hT hV hδ hε htrace hB0 hx.le
    (Real.rpow_nonneg hx.le _) (show 0 ≤ ε^χ*x^(-χ) by positivity)
    (fun j hj => by rw [vs]; exact hld j hj)
    (fun j hj => by rw [vs]; exact hle j hj)
    (fun j hj => by
      rw [vdscale]
      by_cases hjtop : j=n
      · subst j; exact hLogTop
      · have hh := compare 1 V (((j:ℝ)+1)*w-χ) (((j:ℝ)+1)*w+η₂)
          (by norm_num) hB hV.1 hV1 (by linarith)
        have hs := hLogLow (j+1) (by omega)
        simp only [Nat.cast_add,Nat.cast_one] at hs
        exact hs.trans (by simpa only [one_mul] using hh))
    (fun j hj => by rw [rs]; exact hrd j hj)
    (fun j hj => by rw [rs]; exact hre j hj)
    (fun j hj => by
      rw [rdscale]
      by_cases hjtop : j=n+1
      · subst j
        have hh := compare 1 V (((n:ℝ)+1)*w+1-χ) (((n:ℝ)+1)*w+1+η₁)
          (by norm_num) hB hV.1 hV1 (by linarith)
        simpa only [Nat.cast_add,Nat.cast_one,one_mul] using hRadiusTop.trans (by simpa only [one_mul] using hh)
      · exact (hRadiusLow j (by omega)).trans (compare B (V^2)
          ((j:ℝ)*w+1-χ) (((j:ℝ)+1)*w+1+η₁) hB0 le_rfl (sq_nonneg V)
          (by nlinarith [hV.1]) (by linarith)))
    (fun j hj => by rw [vs]; exact hpd j hj)
    (fun j hj => by rw [vs]; exact hpe j hj)
    (fun j hj => by
      rw [vdscale]
      by_cases hjtop : j=n
      · subst j
        exact hScalarTop.trans (compare B V (((n:ℝ)+1)*w-χ) (((n:ℝ)+1)*w+η₁)
          hB0 le_rfl hV.1 hV1 (by linarith))
      · have hs := hScalarLow (j+1) (by omega)
        simp only [Nat.cast_add,Nat.cast_one] at hs
        have hh := hs.trans
          (compare B (V^(3/2:ℝ)) (((j:ℝ)+1)*w-χ) (((j:ℝ)+1)*w+η₄)
            hB0 le_rfl (Real.rpow_nonneg hV.1 _) (Real.rpow_le_one hV.1 hV1 (by norm_num)) (by linarith))
        simpa only [Nat.cast_add,Nat.cast_one] using hh)
  rw [rdscale] at hb
  simpa only [Nat.cast_add,Nat.cast_ofNat] using hb

end CriticalCollapse.C3Fwd
