module

public import CriticalCollapse.Proofs.C3Fwd.LapseSource

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DHO, source integrand weights (P52-GAPS L229–237):
the source auxiliary, low/du, DTOP and D2 weights bound the entire
actual log-lapse integrand, with its literal V gain and exponent.
The finite product estimate and all normal/mixed commutations are
proved inside the application; no commuted integrand is assumed. -/
theorem p53gDho_integrand_from_source_rates
    {n : ℕ} {Λ B x V ε χ w η₁ η₂ η₄ : ℝ} {I J : Set ℝ} {u : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hδ : IsDoubleNullSolution (n+1) Λ (I ×ˢ J) Ωδ rδ φδ)
    (hε : IsDoubleNullSolution (n+1) Λ (I ×ˢ J) Ωε rε φε)
    (hcl : I ×ˢ J ⊆ closure (interior (I ×ˢ J)))
    (hp : (u,V) ∈ I ×ˢ J) (hB : 0 ≤ B)
    (hx : 0 < x) (hx1 : x ≤ 1) (hV : 0 ≤ V) (hV1 : V ≤ 1)
    (hε0 : 0 < ε) (hη₁₄ : η₁ ≤ η₄) (hη₁₂ : η₁ ≤ η₂)
    (hud : ∀ j ≤ n,
      |partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[j] φδ) (u,V)| ≤ B*x^((j:ℝ)*w-1))
    (hue : ∀ j ≤ n,
      |partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[j] φε) (u,V)| ≤ B*x^((j:ℝ)*w-1))
    (hvd : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j+1] φδ) (u,V)| ≤ B*x^(((j:ℝ)+1)*w))
    (hve : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j+1] φε) (u,V)| ≤ B*x^(((j:ℝ)+1)*w))
    (hdu : ∀ j ≤ n,
      |partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[j] φδ) (u,V)-
        partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[j] φε) (u,V)| ≤
          B*ε^χ*V^(3/2:ℝ)*x^((j:ℝ)*w+η₄-1))
    (hdv : ∀ j : ℕ, j ≤ n → j+1 < n+1 →
      |((partialV (I ×ˢ J))^[j+1] φδ) (u,V)-
        ((partialV (I ×ˢ J))^[j+1] φε) (u,V)| ≤
          B*ε^χ*V^(3/2:ℝ)*x^(((j:ℝ)+1)*w+η₄))
    (htop : |((partialV (I ×ˢ J))^[n+1] φδ) (u,V)-
      ((partialV (I ×ˢ J))^[n+1] φε) (u,V)| ≤
        B*ε^χ*V*x^(((n:ℝ)+1)*w+η₁))
    (hΩ : |((partialV (I ×ˢ J))^[n] Ωδ) (u,V)-
      ((partialV (I ×ˢ J))^[n] Ωε) (u,V)| ≤
        B*ε^χ*V*x^((n:ℝ)*w+(w-1)+η₂)) :
    |((partialV (I ×ˢ J))^[n] (Ode4.bn08LogSource Λ (I ×ˢ J) Ωδ φδ)) (u,V)-
      ((partialV (I ×ˢ J))^[n] (Ode4.bn08LogSource Λ (I ×ˢ J) Ωε φε)) (u,V)| ≤
      ((2:ℝ)^(n+1)*B^2+|Λ| *B/2)*ε^χ*V*x^(((n:ℝ)+1)*w+η₁-1) := by
  let D := I ×ˢ J
  have power (j : ℕ) : (x^w)^j=x^((j:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1 <;> ring
  have scale (a : ℝ) (j : ℕ) : x^a*(x^w)^j=x^((j:ℝ)*w+a) := by
    rw [power,← Real.rpow_add hx]
    congr 1 <;> ring
  have invscale (j : ℕ) : x⁻¹*(x^w)^j=x^((j:ℝ)*w-1) := by
    rw [← Real.rpow_neg_one,scale]
    congr 1 <;> ring
  have vscale (j : ℕ) : x^w*(x^w)^j=x^(((j:ℝ)+1)*w) := by
    rw [scale]
    congr 1 <;> ring
  have rateScale (j : ℕ) :
      (ε^χ*V*x^η₁)*x⁻¹*(x^w)^j=ε^χ*V*x^((j:ℝ)*w+η₁-1) := by
    rw [mul_assoc,mul_assoc,invscale,← Real.rpow_add hx]
    congr 2; ring
  have vRateScale (j : ℕ) :
      (ε^χ*V*x^η₁)*(x^w)*(x^w)^j=ε^χ*V*x^(((j:ℝ)+1)*w+η₁) := by
    rw [mul_assoc,mul_assoc,vscale,← Real.rpow_add hx]
    congr 2; ring
  have coeff (C : ℝ) (j : ℕ) :
      C*(ε^χ*V*x^η₁)*x⁻¹*(x^w)^j=C*ε^χ*V*x^((j:ℝ)*w+η₁-1) := by
    calc
      _ = C*((ε^χ*V*x^η₁)*x⁻¹*(x^w)^j) := by ring
      _ = _ := by rw [rateScale]; ring
  have coeffV (C : ℝ) (j : ℕ) :
      C*(ε^χ*V*x^η₁)*(x^w)*(x^w)^j=C*ε^χ*V*x^(((j:ℝ)+1)*w+η₁) := by
    calc
      _ = C*((ε^χ*V*x^η₁)*(x^w)*(x^w)^j) := by ring
      _ = _ := by rw [vRateScale]; ring
  have hV32 : V^(3/2:ℝ) ≤ V := by
    by_cases hv : 0 < V
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hv hV1 (by norm_num : (1:ℝ) ≤ 3/2)
    · have hv0 : V=0 := by linarith
      rw [hv0,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  have compare (p q : ℝ) (hpq : p ≤ q) :
      B*ε^χ*V^(3/2:ℝ)*x^q ≤ B*ε^χ*V*x^p := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hx hx1 hpq
    gcongr
  have comm (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ (n+1:ℕ) f D) (j : ℕ) (hj : j ≤ n) :
      ((partialV D)^[j] (partialU D f)) (u,V)=partialU D ((partialV D)^[j] f) (u,V) :=
    Calc.iterate_partialV_partialU_comm hδ.2.1 hcl j (hf.of_le (by exact_mod_cast (show j+1 ≤ n+1 by omega))) hp
  have hb := p53gDho_lapse_source_difference hJ hJn hδ hε hp hB hx
    (Real.rpow_nonneg hx.le _) (show 0 ≤ ε^χ*V*x^η₁ by positivity)
    (fun j hj => by
      rw [comm φδ hδ.2.2.2.2.1 j hj,mul_assoc,invscale]
      exact hud j hj)
    (fun j hj => by
      rw [comm φε hε.2.2.2.2.1 j hj,mul_assoc,invscale]
      exact hue j hj)
    (fun j hj => by rw [mul_assoc,vscale]; exact hvd j hj)
    (fun j hj => by rw [mul_assoc,vscale]; exact hve j hj)
    (fun j hj => by
      rw [comm φδ hδ.2.2.2.2.1 j hj,comm φε hε.2.2.2.2.1 j hj]
      rw [coeff]
      exact (hdu j hj).trans (compare _ _ (by linarith)))
    (fun j hj => by
      rw [coeffV]
      by_cases htopj : j=n
      · subst j; exact htop
      · exact (hdv j hj (by omega)).trans (compare _ _ (by linarith)))
    (by
      rw [coeff]
      apply hΩ.trans
      have hpw := Real.rpow_le_rpow_of_exponent_ge hx hx1
        (show ((n+1:ℕ):ℝ)*w+η₁-1 ≤ (n:ℝ)*w+(w-1)+η₂ by push_cast; linarith)
      gcongr)
  rw [coeff] at hb
  simpa only [Nat.cast_add,Nat.cast_one] using hb

end CriticalCollapse.C3Fwd
