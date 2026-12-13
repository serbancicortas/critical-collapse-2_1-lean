module

public import CriticalCollapse.Proofs.Remainder.PullbackWithin
public import CriticalCollapse.Proofs.Remainder.ChartWeights

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- Graph node R1F-INIT#V-form (REGION-I-FOURTH L303): the exact
identity sqrt(r) phi_V = v' (sqrt(r) phi_v) composed with the chart,
with all derivatives taken within their coordinate domains. -/
theorem r1fInitVForm_scalar_identity {I O : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {v r φ : ℝ → ℝ} (hmap : MapsTo v I O) {V : ℝ} (hV : V ∈ I)
    (hv : DifferentiableWithinAt ℝ v I V)
    (hφ : DifferentiableWithinAt ℝ φ O (v V)) :
    Real.sqrt (r (v V))*derivWithin (φ ∘ v) I V =
      derivWithin v I V*(Real.sqrt (r (v V))*derivWithin φ O (v V)) := by
  rw [(hφ.hasDerivWithinAt.comp V hv.hasDerivWithinAt hmap).derivWithin (hI V hV)]
  ring

/-- Graph node R1F-INIT#V-form (REGION-I-FOURTH L302–306):
for v=-V^(2n), the exact chart coefficients, the full third-order
chain formula, the bound on every monomial (via their absolute sum),
and the final |V|^(n-4) bound. Here g is the source's fixed-u function
sqrt(r) phi_v. Its transformed value is identified by the companion
scalar identity. Constants precede both coordinate domains and g. -/
theorem r1fInitVForm (n : ℕ) (hn : 4 ≤ n) (C : ℝ) (hC : 0 ≤ C) :
    let v := fun t : ℝ => -(t^(2*n))
    ∃ K > 0, ∀ (I O : Set ℝ), UniqueDiffOn ℝ I → UniqueDiffOn ℝ O →
      ∀ g : ℝ → ℝ, ContDiffOn ℝ 3 g O → MapsTo v I O →
      ∀ V ∈ I, V < 0 →
        (∀ k ∈ Icc (0:ℕ) 3,
          |iteratedDerivWithin k g O (v V)| ≤ C*|v V|^(-(1/2:ℝ)-(k:ℝ))) →
      let v1 := iteratedDerivWithin 1 v I V
      let v2 := iteratedDerivWithin 2 v I V
      let v3 := iteratedDerivWithin 3 v I V
      let v4 := iteratedDerivWithin 4 v I V
      let g0 := g (v V)
      let g1 := iteratedDerivWithin 1 g O (v V)
      let g2 := iteratedDerivWithin 2 g O (v V)
      let g3 := iteratedDerivWithin 3 g O (v V)
      (∀ m ∈ Icc (1:ℕ) 4,
        |iteratedDerivWithin m v I V| =
          ((2*n).descFactorial m:ℝ)*|V|^((2*n:ℝ)-(m:ℝ))) ∧
      iteratedDerivWithin 3 (fun t => derivWithin v I t*g (v t)) I V =
        v4*g0+(4*v1*v3+3*v2^2)*g1+6*v1^2*v2*g2+v1^4*g3 ∧
      (|v4*g0|+4*|v1*v3*g1|+3*|v2^2*g1|+6*|v1^2*v2*g2|+|v1^4*g3| ≤
        K*|V|^((n:ℝ)-4)) ∧
      |iteratedDerivWithin 3 (fun t => derivWithin v I t*g (v t)) I V| ≤
        K*|V|^((n:ℝ)-4) := by
  intro v
  let a : ℝ := (2*n).descFactorial 1
  let b : ℝ := (2*n).descFactorial 2
  let c : ℝ := (2*n).descFactorial 3
  let d : ℝ := (2*n).descFactorial 4
  let K := d*C+4*a*c*C+3*b^2*C+6*a^2*b*C+a^4*C
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨1+K, by positivity, ?_⟩
  intro I O hI hO g hg hmap V hVI hV hgb v1 v2 v3 v4 g0 g1 g2 g3
  have hX : 0 < |V| := abs_pos.mpr hV.ne
  have hv (m : ℕ) (hm : m ≤ 2*n) := chart_derivatives n m hI hVI hm
  have hformula := pullback_third_within hI hO
    (show ContDiffOn ℝ 4 v I by dsimp [v]; fun_prop) hg hmap hVI
  have hcoeff : ∀ m ∈ Icc (1:ℕ) 4,
      |iteratedDerivWithin m v I V| =
        ((2*n).descFactorial m:ℝ)*|V|^((2*n:ℝ)-(m:ℝ)) := by
    intro m hm
    have hm4 : m ≤ 4 := hm.2
    exact hv m (by omega)
  have habs : |v V| = |V|^((2*n:ℝ)) := by
    dsimp [v]
    rw [abs_neg, abs_pow, ← Real.rpow_natCast]
    norm_cast
  have gw (k : ℕ) (hk : k ∈ Icc (0:ℕ) 3) :
      |iteratedDerivWithin k g O (v V)| ≤ C*|V|^(-(n:ℝ)-2*n*k) := by
    have H := hgb k hk
    rw [habs, ← Real.rpow_mul (abs_nonneg V)] at H
    convert H using 1
    congr 1
    congr 1
    ring
  have hv1 : |v1| ≤ a*|V|^(2*n-1:ℝ) := by
    simpa only [v1,a,Nat.cast_one] using (hv 1 (by omega)).le
  have hv2 : |v2| ≤ b*|V|^(2*n-2:ℝ) := by
    simpa only [v2,b,Nat.cast_ofNat] using (hv 2 (by omega)).le
  have hv3 : |v3| ≤ c*|V|^(2*n-3:ℝ) := by
    simpa only [v3,c,Nat.cast_ofNat] using (hv 3 (by omega)).le
  have hv4 : |v4| ≤ d*|V|^(2*n-4:ℝ) := by
    simpa only [v4,d,Nat.cast_ofNat] using (hv 4 (by omega)).le
  have hg0 : |g0| ≤ C*|V|^(-(n:ℝ)) := by simpa using gw 0 (by norm_num)
  have hg1 : |g1| ≤ C*|V|^(-3*n:ℝ) := by convert gw 1 (by norm_num) using 1 <;> congr 1 <;> ring
  have hg2 : |g2| ≤ C*|V|^(-5*n:ℝ) := by convert gw 2 (by norm_num) using 1 <;> congr 1 <;> ring
  have hg3 : |g3| ≤ C*|V|^(-7*n:ℝ) := by convert gw 3 (by norm_num) using 1 <;> congr 1 <;> ring
  obtain ⟨t0,t1,t2,t3,t4,tSum⟩ := chart_weight_sum hX hC ha hb hc hd hv1 hv2 hv3 hv4 hg0 hg1 hg2 hg3
  have hfull : |v4*g0|+4*|v1*v3*g1|+3*|v2^2*g1|+6*|v1^2*v2*g2|+|v1^4*g3| ≤
      K*|V|^((n:ℝ)-4) := by dsimp only [K]; linarith
  have hEnlarge : K*|V|^((n:ℝ)-4) ≤ (1+K)*|V|^((n:ℝ)-4) := by
    gcongr
    linarith
  have hformula' : iteratedDerivWithin 3 (fun t => derivWithin v I t*g (v t)) I V =
      v4*g0+(4*v1*v3+3*v2^2)*g1+6*v1^2*v2*g2+v1^4*g3 := by
    simpa only [v1,v2,v3,v4,g0,g1,g2,g3,iteratedDerivWithin_one] using hformula
  refine ⟨hcoeff,hformula',hfull.trans hEnlarge,?_⟩
  rw [hformula']
  exact tSum.trans hEnlarge

end CriticalCollapse.Remainder
