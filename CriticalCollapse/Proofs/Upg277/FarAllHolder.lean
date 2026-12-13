module

public import CriticalCollapse.Proofs.Upg277.FarHolder
public import CriticalCollapse.Proofs.GtChain176.Mixed

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b ZClass GtChain176

/-- Graph node C3-UPG(iv), complete ordinary far Holder estimate
(619–622): the actual scalar, log-lapse and
radius top jets, including every mixed derivative word, have a
Holder cap affine in the edge size. All coefficients depend only
on lower jets, radius gap and side lengths, before the fields and
edge size. The same coefficient works for every exponent in [0,1]. -/
theorem c3Upg_far_all_holder_low_uniform (r0 K J ell : ℝ)
    (hr0 : 0 < r0) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ u0 u1 v0 v1 γ : ℝ),
      |Λ| ≤ K → u0 < u1 → v0 < v1 → u1-u0 ≤ ell → v1-v0 ≤ ell →
      0 ≤ γ → γ ≤ 1 → ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u0 u1 ×ˢ Icc v0 v1
      let ω := fun p => Real.log (Ω p)
      IsDoubleNullSolution 3 Λ Q Ω r φ →
      JetDist 2 Q Ω (fun _ => 0) J → JetDist 3 Q r (fun _ => 0) K →
      JetDist 2 Q φ (fun _ => 0) K → JetDist 2 Q ω (fun _ => 0) K →
      (∀ p ∈ Q, r0 ≤ r p) → ∀ E : ℝ, 0 ≤ E →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true φ)) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false φ)) (u0,v)| ≤ E) →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true ω)) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false ω)) (u0,v)| ≤ E) →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true (pd Q true r))) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false (pd Q false r))) (u0,v)| ≤ E) →
      (∀ u ∈ Icc u0 u1, ∀ u' ∈ Icc u0 u1,
        |pd Q true (pd Q true (pd Q true (φ))) (u,v0)-pd Q true (pd Q true (pd Q true (φ))) (u',v0)| ≤ E*|u-u'|^γ) →
      (∀ v ∈ Icc v0 v1, ∀ v' ∈ Icc v0 v1,
        |pd Q false (pd Q false (pd Q false (φ))) (u0,v)-pd Q false (pd Q false (pd Q false (φ))) (u0,v')| ≤ E*|v-v'|^γ) →
      (∀ u ∈ Icc u0 u1, ∀ u' ∈ Icc u0 u1,
        |pd Q true (pd Q true (pd Q true (ω))) (u,v0)-pd Q true (pd Q true (pd Q true (ω))) (u',v0)| ≤ E*|u-u'|^γ) →
      (∀ v ∈ Icc v0 v1, ∀ v' ∈ Icc v0 v1,
        |pd Q false (pd Q false (pd Q false (ω))) (u0,v)-pd Q false (pd Q false (pd Q false (ω))) (u0,v')| ≤ E*|v-v'|^γ) →
      (∀ u ∈ Icc u0 u1, ∀ u' ∈ Icc u0 u1,
        |pd Q true (pd Q true (pd Q true (pd Q true (r)))) (u,v0)-pd Q true (pd Q true (pd Q true (pd Q true (r)))) (u',v0)| ≤ E*|u-u'|^γ) →
      (∀ v ∈ Icc v0 v1, ∀ v' ∈ Icc v0 v1,
        |pd Q false (pd Q false (pd Q false (pd Q false (r)))) (u0,v)-pd Q false (pd Q false (pd Q false (pd Q false (r)))) (u0,v')| ≤ E*|v-v'|^γ) →
      (∀ w : List Bool, w.length=3 → holderSemi γ Q (wordPartial Q w φ) ≤ ENNReal.ofReal (C*(1+E))) ∧
      (∀ w : List Bool, w.length=3 → holderSemi γ Q (wordPartial Q w ω) ≤ ENNReal.ofReal (C*(1+E))) ∧
      (∀ w : List Bool, w.length=4 → holderSemi γ Q (wordPartial Q w r) ≤ ENNReal.ofReal (C*(1+E))) := by
  obtain ⟨Cp,hCp,hPure⟩ := c3Upg_far_pure_holder_low_uniform r0 K J ell hr0 hK hJ hell
  obtain ⟨C0,hC0,B,P,hB,hP,hInputs⟩ := c3Upg_far_top_inputs_low_uniform r0 K J ell hr0 hK hJ (by linarith)
  let M := K*K+K*J+4*K*C0
  let R := 8*K^2*C0
  let C := 1+Cp+2*ell*C0+2*ell*M+2*ell*R
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc0 : 0 ≤ 2*ell*C0 := by positivity
  have hcm : 0 ≤ 2*ell*M := by positivity
  have hcr : 0 ≤ 2*ell*R := by positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Λ u0 u1 v0 v1 γ hΛ hu hv huLen hvLen hγ0 hγ1 Ω r φ Q ω hs bΩ br bp bw hr E hE
    eφU eφV eωU eωV erU erV hφU hφV hωU hωV hrU hrV
  let q := 1+E
  let T := C0*q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨bφ,bω,br4,bΩ3,bF2,_,_⟩ := hInputs Λ u0 u1 v0 v1 hΛ hu hv huLen hvLen Ω r φ hs bΩ br bp bw hr E hE
    eφU eφV eωU eωV erU erV
  have hpure := hPure Λ u0 u1 v0 v1 γ hΛ hu hv huLen hvLen hγ0 hγ1 Ω r φ hs bΩ br bp bw hr E hE
    eφU eφV eωU eωV erU erV hφU hφV hωU hωV hrU hrV
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr0.trans_le (hr p hp)
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have hΩ := hs.2.2.2.2.2.1
  have cw : ContDiffOn ℝ 3 ω Q := hs.2.2.1.log (fun p hp => (hΩ p hp).ne')
  have creg := c3Hol_geometry_regular (Λ := Λ) hs.2.1 hs.2.2.1 cr cp hΩ hrad
  have cF := (c3Hol_scalarRemainders_regular hs.2.1 cr cp hrad).1
  have hΛ2 : |Λ/2| ≤ K := by rw [abs_div]; norm_num; linarith [abs_nonneg Λ]
  have bW2 : JetDist 2 Q (omegaForcing Λ Q Ω φ) (fun _ => 0) (M*q) := by
    have bm := c3Upg_jet_product_tame hs.2.1 1 hK hK hT hT
      (pd_contDiffOn hs.2.1 cp true) (pd_contDiffOn hs.2.1 cp false)
      (bp.pd_zero true) (bp.pd_zero false) (bφ.pd_zero true) (bφ.pd_zero false)
    have bn := jetDist_neg hs.2.1
      ((pd_contDiffOn hs.2.1 cp true).mul (pd_contDiffOn hs.2.1 cp false)) contDiffOn_const bm
    have bs := c3Hol_jet_scale hs.2.1 hJ hΛ2 (hs.2.2.1.of_le (by norm_num)) bΩ
    have hh := c3Hol_jet_add hs.2.1
      (((pd_contDiffOn hs.2.1 cp true).mul (pd_contDiffOn hs.2.1 cp false)).neg)
      (contDiffOn_const.mul (hs.2.2.1.of_le (by norm_num)))
      (by simpa only [neg_zero] using bn) bs
    have hbound : K*K+2^1*(T*K+K*T)+K*J ≤ M*q := by
      dsimp [M,T,q]
      nlinarith [mul_nonneg (mul_nonneg hK hK) hE,mul_nonneg (mul_nonneg hK hJ) hE]
    exact (hh.mono hbound).congr (fun p _ => rfl) (fun _ _ => rfl)
  have bR3 : JetDist 3 Q (radiusForcing Λ Ω r) (fun _ => 0) (R*q) := by
    have bm := jetBound_mul hs.2.1 hT hK hs.2.2.1 (cr.of_le (by norm_num)) bΩ3 br
    have bs := c3Hol_jet_scale hs.2.1 (by positivity : 0 ≤ 2^3*T*K) hΛ2
      (hs.2.2.1.mul (cr.of_le (by norm_num))) bm
    have heq : K*(2^3*T*K)=R*q := by dsimp [R,T]; ring
    have bs' : JetDist 3 Q (fun p => Λ/2*(Ω p*r p)) (fun _ => 0) (R*q) := by simpa only [heq] using bs
    exact bs'.congr (fun p _ => by unfold radiusForcing; ring) (fun _ _ => rfl)
  have hs2 : IsDoubleNullSolution 2 Λ Q Ω r φ :=
    ⟨by norm_num,hs.2.1,hs.2.2.1.of_le (by norm_num),cr.of_le (by norm_num),cp.of_le (by norm_num),hs.2.2.2.2.2⟩
  have heq := ctxHol_mixed_equations hs2 hrad
  have hint := ctxHol_rectangle_closure_interior hu hv
  have hCpC : Cp*q ≤ C*q := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq
  have hMix (X : ℝ) (hXC : 2*ell*X ≤ C) : X*q*ell+X*q*ell ≤ C*q := by
    calc X*q*ell+X*q*ell=2*ell*X*q := by ring
      _ ≤ C*q := mul_le_mul_of_nonneg_right hXC hq
  refine ⟨?_,?_,?_⟩
  · apply c3Hol_all_words_holder hs.2.1 hint cp
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using
        (hpure true).1.trans (ENNReal.ofReal_le_ofReal hCpC)
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using
        (hpure false).1.trans (ENNReal.ofReal_le_ofReal hCpC)
    · intro w hw hwu hwv
      have hh := c3Hol_mixed_holder (by positivity : 0 ≤ C0*q) hell huLen hvLen hγ0 hγ1 hs.2.1 hint cp cF heq.1 bF2 w hw hwu hwv
      exact hh.trans (ENNReal.ofReal_le_ofReal (hMix C0 (by dsimp [C]; linarith)))
  · apply c3Hol_all_words_holder hs.2.1 hint cw
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using
        (hpure true).2.1.trans (ENNReal.ofReal_le_ofReal hCpC)
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using
        (hpure false).2.1.trans (ENNReal.ofReal_le_ofReal hCpC)
    · intro w hw hwu hwv
      have hh := c3Hol_mixed_holder (by positivity : 0 ≤ M*q) hell huLen hvLen hγ0 hγ1 hs.2.1 hint cw creg.1 heq.2.1 bW2 w hw hwu hwv
      exact hh.trans (ENNReal.ofReal_le_ofReal (hMix M (by dsimp [C]; linarith)))
  · apply c3Hol_all_words_holder hs.2.1 hint cr
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using
        (hpure true).2.2.trans (ENNReal.ofReal_le_ofReal hCpC)
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using
        (hpure false).2.2.trans (ENNReal.ofReal_le_ofReal hCpC)
    · intro w hw hwu hwv
      have hh := c3Hol_mixed_holder (by positivity : 0 ≤ R*q) hell huLen hvLen hγ0 hγ1 hs.2.1 hint cr creg.2.1 heq.2.2 bR3 w hw hwu hwv
      exact hh.trans (ENNReal.ofReal_le_ofReal (hMix R (by dsimp [C]; linarith)))

end CriticalCollapse.Upg277
