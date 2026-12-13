module

public import CriticalCollapse.Proofs.Upg277.FarAllHolder
public import CriticalCollapse.Proofs.GtChain176.Edges

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b ZClass GtChain176

/-- Graph nodes C3-HOL and C3-UPG(iv), the source mixed exponents
(619–622): the actual scalar top jets are
alpha-Holder and the actual radius/log-lapse top jets are beta-Holder,
with a common bound affine in the edge size. Every coefficient is
fixed from lower jets, radius gap and lengths. The allowed source
case beta=alpha-1/2 uses only beta>=0 and beta<=alpha<=1. -/
theorem c3Upg_far_holder_mixed_exponents_low_uniform (r0 K J ell : ℝ)
    (hr0 : 0 < r0) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ u0 u1 v0 v1 α β : ℝ),
      |Λ| ≤ K → u0 < u1 → v0 < v1 → u1-u0 ≤ ell → v1-v0 ≤ ell →
      0 ≤ β → β ≤ α → α ≤ 1 → ∀ Ω r φ : ℝ × ℝ → ℝ,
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
        |pd Q true (pd Q true (pd Q true (φ))) (u,v0)-pd Q true (pd Q true (pd Q true (φ))) (u',v0)| ≤ E*|u-u'|^α) →
      (∀ v ∈ Icc v0 v1, ∀ v' ∈ Icc v0 v1,
        |pd Q false (pd Q false (pd Q false (φ))) (u0,v)-pd Q false (pd Q false (pd Q false (φ))) (u0,v')| ≤ E*|v-v'|^α) →
      (∀ u ∈ Icc u0 u1, ∀ u' ∈ Icc u0 u1,
        |pd Q true (pd Q true (pd Q true (ω))) (u,v0)-pd Q true (pd Q true (pd Q true (ω))) (u',v0)| ≤ E*|u-u'|^β) →
      (∀ v ∈ Icc v0 v1, ∀ v' ∈ Icc v0 v1,
        |pd Q false (pd Q false (pd Q false (ω))) (u0,v)-pd Q false (pd Q false (pd Q false (ω))) (u0,v')| ≤ E*|v-v'|^β) →
      (∀ u ∈ Icc u0 u1, ∀ u' ∈ Icc u0 u1,
        |pd Q true (pd Q true (pd Q true (pd Q true (r)))) (u,v0)-pd Q true (pd Q true (pd Q true (pd Q true (r)))) (u',v0)| ≤ E*|u-u'|^β) →
      (∀ v ∈ Icc v0 v1, ∀ v' ∈ Icc v0 v1,
        |pd Q false (pd Q false (pd Q false (pd Q false (r)))) (u0,v)-pd Q false (pd Q false (pd Q false (pd Q false (r)))) (u0,v')| ≤ E*|v-v'|^β) →
      (∀ w : List Bool, w.length=3 → holderSemi α Q (wordPartial Q w φ) ≤ ENNReal.ofReal (C*(1+E))) ∧
      (∀ w : List Bool, w.length=3 → holderSemi β Q (wordPartial Q w ω) ≤ ENNReal.ofReal (C*(1+E))) ∧
      (∀ w : List Bool, w.length=4 → holderSemi β Q (wordPartial Q w r) ≤ ENNReal.ofReal (C*(1+E))) := by
  obtain ⟨CA,hCA,hAll⟩ := c3Upg_far_all_holder_low_uniform r0 K J ell hr0 hK hJ hell
  obtain ⟨C0,hC0,B,P,hB,hP,hInputs⟩ := c3Upg_far_top_inputs_low_uniform r0 K J ell hr0 hK hJ (by linarith)
  obtain ⟨S,hS,hScalar⟩ := c3Upg_scalar_pure_holder_tame_uniform r0 K ell hr0 hK hell
  let Z := S*(1+C0)
  let C := 1+Z+2*ell*C0+CA*ell
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hM : 0 ≤ 2*ell*C0 := by positivity
  have hA : 0 ≤ CA*ell := by positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Λ u0 u1 v0 v1 α β hΛ hu hv huLen hvLen hβ hβα hα Ω r φ Q ω hs bΩ br bp bw hr E hE
    eφU eφV eωU eωV erU erV hφU hφV hωU hωV hrU hrV
  let q := 1+E
  let T := C0*q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hEE : E ≤ ell*E := le_mul_of_one_le_left hE hell
  have hE' : 0 ≤ ell*E := by positivity
  have henlarge {a b : ℝ} {f : ℝ → ℝ}
      (hh : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ E*|x-y|^β) :
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ ell*E*|x-y|^β := by
    intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right hEE (Real.rpow_nonneg (abs_nonneg _) _))
  have hgeom := hAll Λ u0 u1 v0 v1 β hΛ hu hv huLen hvLen hβ (hβα.trans hα) Ω r φ hs bΩ br bp bw hr (ell*E) hE'
    (fun u hu' => (eφU u hu').trans hEE) (fun v hv' => (eφV v hv').trans hEE)
    (fun u hu' => (eωU u hu').trans hEE) (fun v hv' => (eωV v hv').trans hEE)
    (fun u hu' => (erU u hu').trans hEE) (fun v hv' => (erV v hv').trans hEE)
    (c3Hol_edge_lower hell huLen hE hβ hβα hα hφU)
    (c3Hol_edge_lower hell hvLen hE hβ hβα hα hφV)
    (henlarge hωU) (henlarge hωV) (henlarge hrU) (henlarge hrV)
  obtain ⟨bφ,bω,br4,bΩ3,bF2,_,_⟩ := hInputs Λ u0 u1 v0 v1 hΛ hu hv huLen hvLen Ω r φ hs bΩ br bp bw hr E hE
    eφU eφV eωU eωV erU erV
  have hpure := hScalar Λ u0 u1 v0 v1 α T E hu hv huLen hvLen (hβ.trans hβα) hα hT hE Ω r φ hs br bp br4 bφ hr hφU hφV
  have hscale : S*(1+T+E)=Z*q := by dsimp [T,Z,q]; ring
  have hZC : S*(1+T+E) ≤ C*q := by
    rw [hscale]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq
  have hGC : CA*(1+ell*E) ≤ C*q := by
    calc CA*(1+ell*E) ≤ CA*(ell*q) := mul_le_mul_of_nonneg_left (by dsimp [q]; nlinarith) hCA.le
      _ = (CA*ell)*q := by ring
      _ ≤ C*q := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr0.trans_le (hr p hp)
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have cF := (c3Hol_scalarRemainders_regular hs.2.1 cr cp hrad).1
  have hs2 : IsDoubleNullSolution 2 Λ Q Ω r φ :=
    ⟨by norm_num,hs.2.1,hs.2.2.1.of_le (by norm_num),cr.of_le (by norm_num),cp.of_le (by norm_num),hs.2.2.2.2.2⟩
  have heq := ctxHol_mixed_equations hs2 hrad
  have hint := ctxHol_rectangle_closure_interior hu hv
  refine ⟨?_,fun w hw => (hgeom.2.1 w hw).trans (ENNReal.ofReal_le_ofReal hGC),
    fun w hw => (hgeom.2.2 w hw).trans (ENNReal.ofReal_le_ofReal hGC)⟩
  apply c3Hol_all_words_holder hs.2.1 hint cp
  · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using
      (hpure true).trans (ENNReal.ofReal_le_ofReal hZC)
  · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using
      (hpure false).trans (ENNReal.ofReal_le_ofReal hZC)
  · intro w hw hwu hwv
    have hh := c3Hol_mixed_holder (by positivity : 0 ≤ C0*q) hell huLen hvLen (hβ.trans hβα) hα hs.2.1 hint cp cF heq.1 bF2 w hw hwu hwv
    have hMC : C0*q*ell+C0*q*ell ≤ C*q := by
      calc C0*q*ell+C0*q*ell=(2*ell*C0)*q := by ring
        _ ≤ C*q := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq
    exact hh.trans (ENNReal.ofReal_le_ofReal hMC)

end CriticalCollapse.Upg277
