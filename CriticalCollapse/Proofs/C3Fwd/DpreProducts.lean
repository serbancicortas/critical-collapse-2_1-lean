module

public import CriticalCollapse.Proofs.C3Fwd.DifferenceRadius
public import CriticalCollapse.Proofs.C3Fwd.ExponentialDifference

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, D3 product step (P52-GAPS L199):
the entire differentiated radius forcing has the literal D3 weight.
The second product is absorbed using eta2 <= w+eta1, including the
additional V factor from D1. No differentiated product bound is assumed. -/
theorem p53gDpre_radius_forcing_product (n : ℕ)
    {J : Set ℝ} {v x ε V χ w η₁ η₂ A B : ℝ}
    {L O R r : ℝ → ℝ}
    (hJ : UniqueDiffOn ℝ J) (hv : v ∈ J)
    (hL : ContDiffOn ℝ n L J) (hO : ContDiffOn ℝ n O J)
    (hR : ContDiffOn ℝ n R J) (hr : ContDiffOn ℝ n r J)
    (hx : 0 < x) (hx1 : x ≤ 1) (hε : 0 < ε)
    (hV : 0 ≤ V) (hV1 : V ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη : η₂ ≤ w+η₁)
    (hLb : ∀ j ≤ n, |iteratedDerivWithin j L J v| ≤
      A*ε^χ*V*x^((j:ℝ)*w+(w-1)+η₂))
    (hOb : ∀ j ≤ n, |iteratedDerivWithin j O J v| ≤
      B*x^((j:ℝ)*w+(w-1)))
    (hRb : ∀ j ≤ n, |iteratedDerivWithin j R J v| ≤
      A*ε^χ*V^2*x^(((j:ℝ)+1)*w+1+η₁))
    (hrb : ∀ j ≤ n, |iteratedDerivWithin j r J v| ≤ B*x^((j:ℝ)*w+1)) :
    |iteratedDerivWithin n (L*r+O*R) J v| ≤
      (2:ℝ)^(n+1)*A*B*ε^χ*V*x^(((n:ℝ)+1)*w+η₂) := by
  have hpow (j : ℕ) : (x^w)^j = x^((j:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    ring
  have hs : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  have hscale (C p : ℝ) (j : ℕ) :
      C*x^p*(x^w)^j = C*x^((j:ℝ)*w+p) := by
    rw [hpow,Real.rpow_add hx]
    ring
  have hLb' : ∀ j ≤ n, |iteratedDerivWithin j L J v| ≤
      (A*ε^χ*V)*x^(w-1+η₂)*(x^w)^j := by
    intro j hj
    rw [hscale]
    convert hLb j hj using 1
    congr 2; ring
  have hrb' : ∀ j ≤ n, |iteratedDerivWithin j r J v| ≤ B*x*(x^w)^j := by
    intro j hj
    have he := hscale B 1 j
    rw [Real.rpow_one] at he
    rw [he]
    exact hrb j hj
  have hOb' : ∀ j ≤ n, |iteratedDerivWithin j O J v| ≤ B*x^(w-1)*(x^w)^j := by
    intro j hj
    rw [hscale]
    exact hOb j hj
  have hRb' : ∀ j ≤ n, |iteratedDerivWithin j R J v| ≤
      (A*ε^χ*V^2)*x^(w+1+η₁)*(x^w)^j := by
    intro j hj
    rw [hscale]
    convert hRb j hj using 1
    congr 2; ring
  have hp₁ := Pa236.p52gPa_product_bound hJ hv hL hr (by positivity : 0 ≤ x^w) hLb' hrb'
  have hp₂ := Pa236.p52gPa_product_bound hJ hv hO hR (by positivity : 0 ≤ x^w) hOb' hRb'
  rw [hs,hpow] at hp₁ hp₂
  have hfirst : |iteratedDerivWithin n (L*r) J v| ≤
      (2:ℝ)^n*A*B*ε^χ*V*x^(((n:ℝ)+1)*w+η₂) := by
    convert hp₁ using 1
    rw [show (2:ℝ)^n*(A*ε^χ*V)*B*x^(w-1+η₂)*x*x^((n:ℝ)*w) =
      ((2:ℝ)^n*A*B*ε^χ*V)*(x^(w-1+η₂)*x^(1:ℝ)*x^((n:ℝ)*w)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hx,← Real.rpow_add hx]
    congr 2; ring
  have hsecond : |iteratedDerivWithin n (O*R) J v| ≤
      (2:ℝ)^n*A*B*ε^χ*V*x^(((n:ℝ)+1)*w+η₂) := by
    have he : (2:ℝ)^n*B*(A*ε^χ*V^2)*x^(w-1)*x^(w+1+η₁)*x^((n:ℝ)*w) =
        (2:ℝ)^n*A*B*ε^χ*V^2*x^(((n:ℝ)+2)*w+η₁) := by
      rw [show (2:ℝ)^n*B*(A*ε^χ*V^2)*x^(w-1)*x^(w+1+η₁)*x^((n:ℝ)*w) =
        ((2:ℝ)^n*A*B*ε^χ*V^2)*(x^(w-1)*x^(w+1+η₁)*x^((n:ℝ)*w)) by ring,
        ← Real.rpow_add hx,← Real.rpow_add hx]
      congr 2; ring
    rw [he] at hp₂
    have hxp : x^(((n:ℝ)+2)*w+η₁) ≤ x^(((n:ℝ)+1)*w+η₂) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
    have hVV : V^2 ≤ V := by nlinarith
    exact hp₂.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hVV (by positivity)) hxp (by positivity) (by positivity))
  have hsum : iteratedDerivWithin n (L*r+O*R) J v =
      iteratedDerivWithin n (L*r) J v+iteratedDerivWithin n (O*R) J v :=
    iteratedDerivWithin_add hv hJ ((hL.mul hr) v hv) ((hO.mul hR) v hv)
  rw [hsum]
  exact (abs_add_le _ _).trans (by rw [pow_succ]; nlinarith)

/-- Graph node P53G-DPRE, D3 from the original radius equations
(P52-GAPS L199): commutation, the complete Leibniz estimate and V
integration give the actual frozen mixed-radius difference. The top
mixed radius estimate and the commuted wave equation are derived here. -/
theorem p53gDpre_mixed_radius_weighted {k : ℕ} {Λ u T x ε χ w η₁ η₂ A B : ℝ}
    {D : Set (ℝ × ℝ)} {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hδ : IsDoubleNullSolution k Λ D Ωδ rδ φδ)
    (hεsol : IsDoubleNullSolution k Λ D Ωε rε φε)
    (hcl : D ⊆ closure (interior D))
    (hT : 0 < T) (hT1 : T ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1) (hε : 0 < ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : η₂ ≤ w+η₁)
    (htrace : ∀ V ∈ Icc 0 T, (u,V) ∈ D)
    (hzero : ∀ j ≤ k, ((partialV D)^[j] (fun p => rδ p-rε p)) (u,0)=0)
    (hzeroU : ∀ i : ℕ, i+1 ≤ k →
      partialU D ((partialV D)^[i] (fun p => rδ p-rε p)) (u,0)=0)
    (hLb : ∀ V ∈ Icc 0 T, ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j] (fun p => Ωδ p-Ωε p)) (u,V)| ≤
        A*ε^χ*V*x^((j:ℝ)*w+(w-1)+η₂))
    (hOb : ∀ V ∈ Icc 0 T, ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j] Ωε) (u,V)| ≤ B*x^((j:ℝ)*w+(w-1)))
    (hA1 : ∀ V ∈ Icc 0 T, ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j+1] (fun p => rδ p-rε p)) (u,V)| ≤
        ε^χ*V*x^(((j:ℝ)+1)*w+1+η₁))
    (hAbase : 1 ≤ A)
    (hrb : ∀ V ∈ Icc 0 T, ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j] rδ) (u,V)| ≤ B*x^((j:ℝ)*w+1)) :
    ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |partialU D ((partialV D)^[i] (fun p => rδ p-rε p)) (u,V)| ≤
        (|Λ|/2*(2:ℝ)^k*A*B)*ε^χ*V^2*x^(((i:ℝ)+1)*w+η₂) := by
  let R := fun p => rδ p-rε p
  let H := fun p => (Λ/2)*((Ωδ p-Ωε p)*rδ p+Ωε p*R p)
  have hR : ContDiffOn ℝ (k+1:ℕ) R D := hδ.2.2.2.1.sub hεsol.2.2.2.1
  have hD := hδ.2.1
  have hRbound : ∀ V ∈ Icc 0 T, ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j] R) (u,V)| ≤ A*ε^χ*V^2*x^(((j:ℝ)+1)*w+1+η₁) := by
    intro V hV j hj
    have hjet : ContDiffOn ℝ 1 ((partialV D)^[j] R) D :=
      Calc.contDiffOn_iterate_partialV hD j 1 (hR.of_le (by norm_cast; omega))
    have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt
        (fun t => ((partialV D)^[j] R) (u,t))
        (((partialV D)^[j+1] R) (u,t)) (Icc 0 T) t := by
      intro t ht
      have hh := (hjet.differentiableOn one_ne_zero (u,t) (htrace t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
        t ((hasDerivWithinAt_const t (Icc 0 T) u).prodMk (hasDerivWithinAt_id t (Icc 0 T))) htrace
      simp only [Function.comp_def] at hh
      convert hh using 1
      change ((partialV D)^[j+1] R) (u,t)=partialV D (((partialV D)^[j]) R) (u,t)
      rw [Function.iterate_succ_apply']
    have hh := p53gDpre_quadratic_increment
      (A := ε^χ*x^(((j:ℝ)+1)*w+1+η₁)) (by positivity) hV hd
      (hzero j (by omega)) (fun t ht => by convert hA1 t ht j hj using 1; ring)
    exact hh.trans (by nlinarith [show 0 ≤ ε^χ*V^2*x^(((j:ℝ)+1)*w+1+η₁) by positivity])
  have heq : EqOn (partialV D (partialU D R)) H D := by
    intro p hp
    rw [Calc.partialV_partialU_comm hD hcl
      (hR.of_le (by exact_mod_cast (show 2 ≤ k+1 by have := hδ.1; omega))) hp]
    have hsubEq : EqOn (partialV D R) (fun q => partialV D rδ q-partialV D rε q) D := by
      intro q hq
      exact DoubleNull.partialV_sub (hD q hq)
        (hδ.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)) q hq)
        (hεsol.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)) q hq)
    rw [Calc.partialU_congr hsubEq hp]
    rw [DoubleNull.partialU_sub (hD p hp)
      ((Calc.contDiffOn_partialV hD hδ.2.2.2.1).differentiableOn (by exact_mod_cast (show k ≠ 0 by have := hδ.1; omega)) p hp)
      ((Calc.contDiffOn_partialV hD hεsol.2.2.2.1).differentiableOn (by exact_mod_cast (show k ≠ 0 by have := hδ.1; omega)) p hp)]
    dsimp only [H,R]
    have eδ := (hδ.2.2.2.2.2.2 p hp).2.1
    have eε := (hεsol.2.2.2.2.2.2 p hp).2.1
    linear_combination (eδ-eε)/2
  intro V hV i hi
  have hHu : ContDiffOn ℝ k (partialU D R) D := Calc.contDiffOn_partialU hD hR
  have hjet : ContDiffOn ℝ 1 ((partialV D)^[i] (partialU D R)) D :=
    Calc.contDiffOn_iterate_partialV hD i 1 (hHu.of_le (by norm_cast; omega))
  have hcomm := Calc.iterate_partialV_partialU_comm hD hcl i
    (hR.of_le (by norm_cast; omega))
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt
      (fun t => ((partialV D)^[i] (partialU D R)) (u,t))
      (((partialV D)^[i] H) (u,t)) (Icc 0 T) t := by
    intro t ht
    have hh := (hjet.differentiableOn one_ne_zero (u,t) (htrace t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t ((hasDerivWithinAt_const t (Icc 0 T) u).prodMk (hasDerivWithinAt_id t (Icc 0 T))) htrace
    simp only [Function.comp_def] at hh
    convert hh using 1
    change ((partialV D)^[i] H) (u,t)=partialV D (((partialV D)^[i]) (partialU D R)) (u,t)
    rw [← Function.iterate_succ_apply' (partialV D) i (partialU D R),
      Function.iterate_succ_apply,Calc.iterate_partialV_congr i heq (htrace t ht)]
  have hbound : ∀ t ∈ Icc 0 T,
      |((partialV D)^[i] H) (u,t)| ≤
        (|Λ|/2*(2:ℝ)^k*A*B)*ε^χ*t*x^(((i:ℝ)+1)*w+η₂) := by
    intro t ht
    have hJ := uniqueDiffOn_Icc hT
    have trace (j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ j f D) :=
      Bt233.iterate_partialV_trace hJ hD htrace j hf t ht
    have hLs : ContDiffOn ℝ i (fun t => Ωδ (u,t)-Ωε (u,t)) (Icc 0 T) :=
      ((hδ.2.2.1.sub hεsol.2.2.1).of_le (by exact_mod_cast (show i ≤ k by omega))).comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hOs : ContDiffOn ℝ i (fun t => Ωε (u,t)) (Icc 0 T) :=
      (hεsol.2.2.1.of_le (by exact_mod_cast (show i ≤ k by omega))).comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hRs : ContDiffOn ℝ i (fun t => R (u,t)) (Icc 0 T) :=
      (hR.of_le (by exact_mod_cast (show i ≤ k+1 by omega))).comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hrs : ContDiffOn ℝ i (fun t => rδ (u,t)) (Icc 0 T) :=
      (hδ.2.2.2.1.of_le (by exact_mod_cast (show i ≤ k+1 by omega))).comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hHb : ContDiffOn ℝ i H D := contDiffOn_const.mul
      ((((hδ.2.2.1.sub hεsol.2.2.1).of_le (by exact_mod_cast (show i ≤ k by omega))).mul
        (hδ.2.2.2.1.of_le (by exact_mod_cast (show i ≤ k+1 by omega)))).add
      ((hεsol.2.2.1.of_le (by exact_mod_cast (show i ≤ k by omega))).mul
        (hR.of_le (by exact_mod_cast (show i ≤ k+1 by omega)))))
    rw [trace i H hHb]
    change |iteratedDerivWithin i (fun t => (Λ/2)*
      ((Ωδ (u,t)-Ωε (u,t))*rδ (u,t)+Ωε (u,t)*R (u,t))) (Icc 0 T) t| ≤ _
    rw [iteratedDerivWithin_const_mul_field,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hLb' : ∀ l ≤ i, |iteratedDerivWithin l
        (fun t => Ωδ (u,t)-Ωε (u,t)) (Icc 0 T) t| ≤
        A*ε^χ*t*x^((l:ℝ)*w+(w-1)+η₂) := by
      intro l hl
      rw [← trace l (fun p => Ωδ p-Ωε p)
        ((hδ.2.2.1.sub hεsol.2.2.1).of_le (by exact_mod_cast (show l ≤ k by omega)))]
      exact hLb t ht l (by omega)
    have hOb' : ∀ l ≤ i, |iteratedDerivWithin l
        (fun t => Ωε (u,t)) (Icc 0 T) t| ≤ B*x^((l:ℝ)*w+(w-1)) := by
      intro l hl
      rw [← trace l Ωε (hεsol.2.2.1.of_le (by exact_mod_cast (show l ≤ k by omega)))]
      exact hOb t ht l (by omega)
    have hRb' : ∀ l ≤ i, |iteratedDerivWithin l
        (fun t => R (u,t)) (Icc 0 T) t| ≤ A*ε^χ*t^2*x^(((l:ℝ)+1)*w+1+η₁) := by
      intro l hl
      rw [← trace l R (hR.of_le (by exact_mod_cast (show l ≤ k+1 by omega)))]
      exact hRbound t ht l (by omega)
    have hrb' : ∀ l ≤ i, |iteratedDerivWithin l
        (fun t => rδ (u,t)) (Icc 0 T) t| ≤ B*x^((l:ℝ)*w+1) := by
      intro l hl
      rw [← trace l rδ (hδ.2.2.2.1.of_le (by exact_mod_cast (show l ≤ k+1 by omega)))]
      exact hrb t ht l (by omega)
    have hp := p53gDpre_radius_forcing_product i hJ ht hLs hOs hRs hrs
      hx hx1 hε ht.1 (ht.2.trans hT1) hA hB hη hLb' hOb' hRb' hrb'
    calc
      _ ≤ (|Λ|/2)*((2:ℝ)^(i+1)*A*B*ε^χ*t*x^(((i:ℝ)+1)*w+η₂)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (|Λ|/2*(2:ℝ)^(i+1)*A*B)*ε^χ*t*x^(((i:ℝ)+1)*w+η₂) := by ring
      _ ≤ _ := by gcongr <;> first | exact ht.1 | norm_num
  have hz : ((partialV D)^[i] (partialU D R)) (u,0)=0 := by
    rw [hcomm (htrace 0 ⟨le_rfl,hT.le⟩)]
    exact hzeroU i hi
  have hh := p53gDpre_quadratic_increment
    (A := (|Λ|/2*(2:ℝ)^k*A*B)*ε^χ*x^(((i:ℝ)+1)*w+η₂))
    (by positivity) hV hd hz (fun t ht => by convert hbound t ht using 1; ring)
  rw [hcomm (htrace V hV)] at hh
  convert hh using 1; ring

end CriticalCollapse.C3Fwd
