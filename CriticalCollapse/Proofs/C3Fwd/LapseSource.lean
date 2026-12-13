module

public import CriticalCollapse.Proofs.C3Fwd.RadiusDifference
public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DHO, the complete log-lapse integrand
(P52-GAPS L229–237): all normal derivatives of the actual log-lapse
source difference obey the normalized source scale. The proof
differentiates both original sources, estimates their full binomial
product difference, and includes the lapse potential term. -/
theorem p53gDho_lapse_source_difference {n : ℕ} {Λ C x t ρ : ℝ}
    {I J : Set ℝ} {u V : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hδ : IsDoubleNullSolution (n+1) Λ (I ×ˢ J) Ωδ rδ φδ)
    (hε : IsDoubleNullSolution (n+1) Λ (I ×ˢ J) Ωε rε φε)
    (hp : (u,V) ∈ I ×ˢ J)
    (hC : 0 ≤ C) (hx : 0 < x) (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (hud : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j] (partialU (I ×ˢ J) φδ)) (u,V)| ≤ C*x⁻¹*t^j)
    (hue : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j] (partialU (I ×ˢ J) φε)) (u,V)| ≤ C*x⁻¹*t^j)
    (hvd : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j+1] φδ) (u,V)| ≤ C*t*t^j)
    (hve : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j+1] φε) (u,V)| ≤ C*t*t^j)
    (hdu : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j] (partialU (I ×ˢ J) φδ)) (u,V)-
        ((partialV (I ×ˢ J))^[j] (partialU (I ×ˢ J) φε)) (u,V)| ≤ C*ρ*x⁻¹*t^j)
    (hdv : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j+1] φδ) (u,V)-((partialV (I ×ˢ J))^[j+1] φε) (u,V)| ≤ C*ρ*t*t^j)
    (hΩ : |((partialV (I ×ˢ J))^[n] Ωδ) (u,V)-((partialV (I ×ˢ J))^[n] Ωε) (u,V)| ≤
      C*ρ*x⁻¹*t^(n+1)) :
    |((partialV (I ×ˢ J))^[n] (Ode4.bn08LogSource Λ (I ×ˢ J) Ωδ φδ)) (u,V)-
      ((partialV (I ×ˢ J))^[n] (Ode4.bn08LogSource Λ (I ×ˢ J) Ωε φε)) (u,V)| ≤
      ((2:ℝ)^(n+1)*C^2+|Λ| *C/2)*ρ*x⁻¹*t^(n+1) := by
  let D := I ×ˢ J
  let Ud := fun j => ((partialV D)^[j] (partialU D φδ)) (u,V)
  let Ue := fun j => ((partialV D)^[j] (partialU D φε)) (u,V)
  let Pd := fun j => ((partialV D)^[j+1] φδ) (u,V)
  let Pe := fun j => ((partialV D)^[j+1] φε) (u,V)
  have hprod := Fb241.p52gLr_convolution hC hC (inv_pos.mpr hx).le ht ht hρ
    Ud Pd Ue Pe hud hvd hue hve hdu hdv
  have hD := hδ.2.1
  have hUd : ContDiffOn ℝ n (partialU D φδ) D := Calc.contDiffOn_partialU hD hδ.2.2.2.2.1
  have hUe : ContDiffOn ℝ n (partialU D φε) D := Calc.contDiffOn_partialU hD hε.2.2.2.2.1
  have hPd : ContDiffOn ℝ n (partialV D φδ) D := Calc.contDiffOn_partialV hD hδ.2.2.2.2.1
  have hPe : ContDiffOn ℝ n (partialV D φε) D := Calc.contDiffOn_partialV hD hε.2.2.2.2.1
  have hproduct (φ : ℝ × ℝ → ℝ) (hU : ContDiffOn ℝ n (partialU D φ) D)
      (hP : ContDiffOn ℝ n (partialV D φ) D) :
      ((partialV D)^[n] (fun p => partialU D φ p*partialV D φ p)) (u,V) =
        ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
          ((partialV D)^[j] (partialU D φ)) (u,V)*((partialV D)^[n-j+1] φ) (u,V) := by
    rw [Bnc04b.auxiliaryNormal_product hJ hJn hD hU hP hp]
    unfold Bnc04b.auxiliaryJetProduct
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [D]
    rw [← Function.iterate_succ_apply]
  have hsource (Ω φ : ℝ × ℝ → ℝ)
      (hΩ : ContDiffOn ℝ n Ω D) (hU : ContDiffOn ℝ n (partialU D φ) D)
      (hP : ContDiffOn ℝ n (partialV D φ) D) :
      ((partialV D)^[n] (Ode4.bn08LogSource Λ D Ω φ)) (u,V) =
        -((partialV D)^[n] (fun p => partialU D φ p*partialV D φ p)) (u,V)+
          (Λ/2)*((partialV D)^[n] Ω) (u,V) := by
    have he : EqOn (Ode4.bn08LogSource Λ D Ω φ)
        (fun p => (-1:ℝ)*(partialU D φ p*partialV D φ p)+(Λ/2)*Ω p) D := by
      intro p _
      dsimp only [Ode4.bn08LogSource]
      ring
    rw [Calc.iterate_partialV_congr n he hp,
      Bnc04b.auxiliaryNormal_add hD n (contDiffOn_const.mul (hU.mul hP))
        (contDiffOn_const.mul hΩ) (u,V) hp,
      Bnc04b.auxiliaryNormal_const_mul hD n (-1) (hU.mul hP) (u,V) hp,
      Bnc04b.auxiliaryNormal_const_mul hD n (Λ/2) hΩ (u,V) hp]
    ring
  rw [hsource Ωδ φδ (hδ.2.2.1.of_le (by exact_mod_cast Nat.le_succ n)) hUd hPd,
    hsource Ωε φε (hε.2.2.1.of_le (by exact_mod_cast Nat.le_succ n)) hUe hPe,
    hproduct φδ hUd hPd,hproduct φε hUe hPe]
  have hpot : |(Λ/2)*(((partialV D)^[n] Ωδ) (u,V)-((partialV D)^[n] Ωε) (u,V))| ≤
      (|Λ| *C/2)*ρ*x⁻¹*t^(n+1) := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left hΩ (by positivity)).trans_eq (by ring)
  have hsum := hprod.2.2
  dsimp only [Ud,Ue,Pd,Pe] at hsum
  calc
    _ = |-(∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
          ((partialV D)^[j] (partialU D φδ)) (u,V)*((partialV D)^[n-j+1] φδ) (u,V)-
        ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
          ((partialV D)^[j] (partialU D φε)) (u,V)*((partialV D)^[n-j+1] φε) (u,V))+
        (Λ/2)*(((partialV D)^[n] Ωδ) (u,V)-((partialV D)^[n] Ωε) (u,V))| := by
          congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_neg]
      have hh := add_le_add hsum hpot
      convert hh using 1
      rw [pow_succ]
      ring)

end CriticalCollapse.C3Fwd
