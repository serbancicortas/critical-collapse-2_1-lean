module

public import CriticalCollapse.Proofs.Upg277.FarInputs
public import CriticalCollapse.Proofs.Upg277.GeometryTameHolder
public import CriticalCollapse.Proofs.Upg277.ScalarTameHolder

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b ZClass GtChain176

/-- Graph node C3-UPG(iv), actual affine far Holder propagation
(619–622): every pure top Holder seminorm is
bounded affinely by the edge sup and Holder size. The coefficient
uses only the lower jets, radius gap and side lengths. All interior
high sup, forcing and remainder inputs are derived internally. The
exponent can be chosen anywhere in [0,1] with the same coefficient. -/
theorem c3Upg_far_pure_holder_low_uniform (r0 K J ell : ℝ)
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
      ∀ d : Bool,
        holderSemi γ Q (pd Q d (pd Q d (pd Q d φ))) ≤ ENNReal.ofReal (C*(1+E)) ∧
        holderSemi γ Q (pd Q d (pd Q d (pd Q d ω))) ≤ ENNReal.ofReal (C*(1+E)) ∧
        holderSemi γ Q (pd Q d (pd Q d (pd Q d (pd Q d r)))) ≤ ENNReal.ofReal (C*(1+E)) := by
  obtain ⟨C0,hC0,B,P,hB,hP,hInputs⟩ := c3Upg_far_top_inputs_low_uniform r0 K J ell hr0 hK hJ (by linarith)
  obtain ⟨S,hS,hScalar⟩ := c3Upg_scalar_pure_holder_tame_uniform r0 K ell hr0 hK hell
  let A := P+K+1
  let Z := S*(1+C0)
  let G := fun X : ℝ => 1+ell*(A*X+(C0*A+B*(1+C0))*ell)+(A*C0+P)*ell
  let C := 1+Z+G Z+G (G Z)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hKA : K ≤ A := by dsimp [A]; linarith
  have hPA : P ≤ A := by dsimp [A]; linarith
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hG (X : ℝ) (hX : 0 ≤ X) : 0 ≤ G X := by dsimp [G]; positivity
  have hGZ := hG Z hZ
  have hGGZ := hG (G Z) hGZ
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Λ u0 u1 v0 v1 γ hΛ hu hv huLen hvLen hγ0 hγ1 Ω r φ Q ω hs bΩ br bp bw hr E hE
    eφU eφV eωU eωV erU erV hφU hφV hωU hωV hrU hrV
  let q := 1+E
  let T := C0*q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hqT : q ≤ T := by dsimp [T]; exact le_mul_of_one_le_left hq hC0
  have hET : E ≤ T := by dsimp [q] at hqT; linarith
  obtain ⟨bφ,bω,br4,bΩ3,bF2,bRad,bRem⟩ := hInputs Λ u0 u1 v0 v1 hΛ hu hv huLen hvLen Ω r φ hs bΩ br bp bw hr E hE
    eφU eφV eωU eωV erU erV
  have hz : ∀ d : Bool, holderSemi γ Q (pd Q d (pd Q d (pd Q d φ))) ≤ ENNReal.ofReal (Z*q) := by
    have hh := hScalar Λ u0 u1 v0 v1 γ T E hu hv huLen hvLen hγ0 hγ1 hT hE Ω r φ hs br bp br4 bφ hr hφU hφV
    have heq : S*(1+T+E)=Z*q := by dsimp [T,Z,q]; ring
    simpa only [heq] using hh
  have hR1 (d : Bool) :
      JetDist 1 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) (B*(1+T)) ∧
      JetDist 1 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) (B*(1+T)) :=
    ⟨(bRem d).2.2.1.mono (mul_le_mul_of_nonneg_left (by linarith : 1+E ≤ 1+T) hB),
      (bRem d).2.2.2.mono (mul_le_mul_of_nonneg_left (by linarith : 1+E ≤ 1+T) hB)⟩
  have hR0 (d : Bool) := And.intro (bRem d).1 (bRem d).2.1
  have hgeometry := c3Upg_geometry_pure_holder_tame hu hv hA hK hT hB hP
    (by positivity : 0 ≤ Z*q) hE hKA hell huLen hvLen hγ0 hγ1 hs
    (fun p hp => hr0.trans_le (hr p hp)) br4 bφ bω bp (bRad.mono hPA) hR1 hR0 hz
    ⟨hωU,hωV⟩ ⟨hrU,hrV⟩
  let W := E+ell*(A*(Z*q)+(T*A+B*(1+T))*ell)+(A*T+P)*ell
  have hnum (X : ℝ) :
      E+ell*(A*(X*q)+(T*A+B*(1+T))*ell)+(A*T+P)*ell ≤ G X*q := by
    have hE1 : E ≤ q := by dsimp [q]; linarith
    have h1T : 1+T ≤ (1+C0)*q := by dsimp [T,q]; nlinarith
    have hPq : P ≤ P*q := by dsimp [q]; nlinarith [mul_nonneg hP hE]
    calc E+ell*(A*(X*q)+(T*A+B*(1+T))*ell)+(A*T+P)*ell
        ≤ q+ell*(A*(X*q)+(T*A+B*((1+C0)*q))*ell)+(A*T+P*q)*ell := by gcongr
      _ = G X*q := by dsimp [G,T]; ring
  have hW : W ≤ G Z*q := hnum Z
  have hR : E+ell*(A*W+(T*A+B*(1+T))*ell)+(A*T+P)*ell ≤ G (G Z)*q := by
    calc E+ell*(A*W+(T*A+B*(1+T))*ell)+(A*T+P)*ell
        ≤ E+ell*(A*(G Z*q)+(T*A+B*(1+T))*ell)+(A*T+P)*ell := by gcongr
      _ ≤ G (G Z)*q := hnum (G Z)
  have hZC : Z*q ≤ C*q := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq
  have hWC : W ≤ C*q := hW.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq)
  have hRC : E+ell*(A*W+(T*A+B*(1+T))*ell)+(A*T+P)*ell ≤ C*q :=
    hR.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq)
  intro d
  exact ⟨(hz d).trans (ENNReal.ofReal_le_ofReal hZC),
    (hgeometry.1 d).trans (ENNReal.ofReal_le_ofReal hWC),
    (hgeometry.2 d).trans (ENNReal.ofReal_le_ofReal hRC)⟩

end CriticalCollapse.Upg277
