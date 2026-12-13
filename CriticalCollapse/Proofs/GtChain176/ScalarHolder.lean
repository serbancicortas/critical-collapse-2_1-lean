module

public import CriticalCollapse.Proofs.GtChain176.ScalarBounds

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b

/-- Graph node C3-HOL: pure third scalar jets
have their actual transport derivatives, even at the top classical order. -/
theorem c3Hol_scalar_top_transport {Λ u₀ u₁ v₀ v₁ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hs : IsDoubleNullSolution 3 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω r φ)
    (hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, 0 < r p) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    (∀ p ∈ Q, HasDerivWithinAt (fun v => pd Q true (pd Q true (pd Q true φ)) (p.1,v))
      (scalarCoeff Q true r p*pd Q true (pd Q true (pd Q true φ)) p+scalarRemainder3 Q true r φ p)
      (Icc v₀ v₁) p.2) ∧
    (∀ p ∈ Q, HasDerivWithinAt (fun u => pd Q false (pd Q false (pd Q false φ)) (u,p.2))
      (scalarCoeff Q false r p*pd Q false (pd Q false (pd Q false φ)) p+scalarRemainder3 Q false r φ p)
      (Icc u₀ u₁) p.1) := by
  dsimp only
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have cf := (c3Hol_scalarRemainders_regular hs.2.1 cr cp hr).1
  have ht := ctxHol_wave_top_transverse hu hv 2 hs.2.1 (by simpa using cp)
    (cp.of_le (by norm_num)) cf (c3Hol_scalar_mixed hu hv hs hr true)
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at ht
  constructor
  · intro p hp
    exact (ht.1 p hp).congr_deriv (c3Hol_scalar_commute_twice hs.2.1 cr cp hr true
      (c3Hol_scalar_mixed hu hv hs hr true) hp)
  · intro p hp
    exact (ht.2 p hp).congr_deriv (c3Hol_scalar_commute_twice hs.2.1 cr cp hr false
      (c3Hol_scalar_mixed hu hv hs hr false) hp)

/-- Graph node C3-HOL: uniform pure third scalar
Hölder propagation, affine in the edge top-order Hölder constant. The
constant is fixed from the radius gap, C³ sup control and side lengths,
before the exponent, rectangle, solution and edge Hölder size. -/
theorem c3Hol_scalar_pure_holder (r₀ K ell : ℝ) (hr₀ : 0 < r₀) (hK : 0 ≤ K) (hell : 1 ≤ ell) :
    ∃ C > 0, ∀ (Λ u₀ u₁ v₀ v₁ γ E : ℝ),
      u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
      0 ≤ γ → γ ≤ 1 → 0 ≤ E → ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
      IsDoubleNullSolution 3 Λ Q Ω r φ →
      JetDist 4 Q r (fun _ => 0) K → JetDist 3 Q φ (fun _ => 0) K →
      (∀ p ∈ Q, r₀ ≤ r p) →
      (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
        |pd Q true (pd Q true (pd Q true φ)) (u,v₀)-pd Q true (pd Q true (pd Q true φ)) (u',v₀)| ≤ E*|u-u'|^γ) →
      (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
        |pd Q false (pd Q false (pd Q false φ)) (u₀,v)-pd Q false (pd Q false (pd Q false φ)) (u₀,v')| ≤ E*|v-v'|^γ) →
      ∀ d : Bool, ZClass.holderSemi γ Q (pd Q d (pd Q d (pd Q d φ))) ≤ ENNReal.ofReal (C*(1+E)) := by
  obtain ⟨B,hB,hbound⟩ := c3Hol_scalarRemainder_uniform r₀ K hr₀ hK
  let a := Real.exp (B*ell)
  let b := ell^2*(B*K+B)*a+(B*K+B)*ell
  let C := 1+a+b
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Λ u₀ u₁ v₀ v₁ γ E hu hv huLen hvLen hγ0 hγ1 hE Ω r φ Q hs br bp hr hedgeU hedgeV
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hr p hp)
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have hreg := c3Hol_scalarRemainders_regular hs.2.1 cr cp hrad
  have ca (d : Bool) : ContDiffOn ℝ 3 (scalarCoeff Q d r) Q := c3Hol_scalarCoeff_regular hs.2.1 cr hrad d
  have ba (d : Bool) := (hbound Q hs.2.1 r φ cr cp br bp hr d).1
  have bR (d : Bool) := (hbound Q hs.2.1 r φ cr cp br bp hr d).2
  have fcont (d : Bool) : ContinuousOn (pd Q d (pd Q d (pd Q d φ))) Q := by
    have h := pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 cp d) d) d
    exact h.continuousOn
  have fb (d : Bool) : ∀ p ∈ Q, |pd Q d (pd Q d (pd Q d φ)) p| ≤ K := by
    intro p hp
    simpa only [sub_zero] using (((bp.pd_zero d).pd_zero d).pd_zero d).zero p hp
  have ab (d : Bool) : ∀ p ∈ Q, |scalarCoeff Q d r p| ≤ B := by
    intro p hp; simpa only [sub_zero] using (ba d).zero p hp
  have rb (d : Bool) : ∀ p ∈ Q, |scalarRemainder3 Q d r φ p| ≤ B := by
    intro p hp; simpa only [sub_zero] using (bR d).zero p hp
  have al (d : Bool) := c3Hol_jet_lipschitz ((ca d).of_le (by norm_num)) (ba d).lower.lower
  have rl (d : Bool) := c3Hol_jet_lipschitz (hreg.2 d).2 (bR d)
  have ht := c3Hol_scalar_top_transport hu hv hs hrad
  have hnum : (E+ell^2*(B*K+B))*Real.exp (B*ell)+(B*K+B)*ell ≤ C*(1+E) := by
    change (E+ell^2*(B*K+B))*a+(B*K+B)*ell ≤ C*(1+E)
    have he : 0 ≤ E*b := mul_nonneg hE hb
    dsimp [C,b] at *
    nlinarith
  intro d
  cases d
  · exact (Long.ctxHol_linear_rectangle_holder_lipschitz_v hell hu.le huLen hvLen hγ0 hγ1
      hB hB hB hK hB hE (fcont false) (ca false).continuousOn (hreg.2 false).2.continuousOn
      (ab false) (rb false) (fb false)
      (fun v hv' v' hv'' u hu' => (al false).2 u hu' v hv' v' hv'')
      (fun v hv' v' hv'' u hu' => (rl false).2 u hu' v hv' v' hv'') hedgeV ht.2).trans
        (ENNReal.ofReal_le_ofReal hnum)
  · exact (Long.ctxHol_linear_rectangle_holder hell hv.le huLen hvLen hγ0 hγ1
      hB hB hB hK hB hE (fcont true) (ca true).continuousOn (hreg.2 true).2.continuousOn
      (ab true) (rb true) (fb true) (al true).1 (rl true).1 hedgeU ht.1).trans
        (ENNReal.ofReal_le_ofReal hnum)

end CriticalCollapse.GtChain176
