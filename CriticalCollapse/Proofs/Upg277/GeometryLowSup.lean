module

public import CriticalCollapse.Proofs.Upg277.GeometryLowForcing
public import CriticalCollapse.Proofs.GtChain176.GeometryTransport

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), transport integration (619–622): a bounded within-interval derivative gives the exact
edge-plus-length-times-forcing supremum bound. -/
theorem transport_sup_of_bound {a b ell D E : ℝ} {f f' : ℝ → ℝ}
    (hD : 0 ≤ D) (hlen : b-a ≤ ell)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hb : ∀ t ∈ Icc a b, |f' t| ≤ D) (he : |f a| ≤ E) :
    ∀ t ∈ Icc a b, |f t| ≤ E+ell*D := by
  intro t ht
  have hm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs)
    (show a ∈ Icc a b from ⟨le_rfl,ht.1.trans ht.2⟩) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hm
  calc |f t| ≤ |f a|+|f t-f a| := by
        simpa only [add_sub_cancel] using abs_add_le (f a) (f t-f a)
    _ ≤ E+D*(t-a) := add_le_add he hm
    _ ≤ E+ell*D := by nlinarith [mul_le_mul_of_nonneg_left (by linarith only [ht.2,hlen] : t-a ≤ ell) hD]

/-- Graph node C3-UPG(iv), sequential geometry sup propagation
(619–622): coefficients fixed by the low jet caps
and side lengths give affine pure third-log-lapse and fourth-radius
bounds in the scalar third-jet cap S and geometry edge cap E. No
interior top geometry bound is assumed. -/
theorem c3Upg_geometry_pure_sup_low_uniform (K J F ell : ℝ)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ u0 u1 v0 v1 : ℝ),
      |Λ| ≤ K → u0 < u1 → v0 < v1 → u1-u0 ≤ ell → v1-v0 ≤ ell →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u0 u1 ×ˢ Icc v0 v1
      let ω := fun p => Real.log (Ω p)
      IsDoubleNullSolution 3 Λ Q Ω r φ →
      JetDist 2 Q Ω (fun _ => 0) J → JetDist 3 Q r (fun _ => 0) K →
      JetDist 2 Q φ (fun _ => 0) K → JetDist 2 Q ω (fun _ => 0) K →
      JetDist 1 Q (phiForcing Q r φ) (fun _ => 0) F →
      (∀ p ∈ Q, 0 < r p) → ∀ S E : ℝ, 0 ≤ S → 0 ≤ E →
      (∀ d : Bool, ∀ p ∈ Q, |pd Q d (pd Q d (pd Q d φ)) p| ≤ S) →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true ω)) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false ω)) (u0,v)| ≤ E) →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true (pd Q true r))) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false (pd Q false r))) (u0,v)| ≤ E) →
      ∀ d : Bool, ∀ p ∈ Q,
        |pd Q d (pd Q d (pd Q d ω)) p| ≤ C*(1+S+E) ∧
        |pd Q d (pd Q d (pd Q d (pd Q d r))) p| ≤ C*(1+S+E) := by
  obtain ⟨B,hB,hbound⟩ := c3Upg_geometryForcing_low_uniform K J F hK hJ hF
  let CW := 1+ell*K+ell*B
  let CR := 1+ell*B*CW+ell*B
  let C := CW+CR
  have hCW : 0 < CW := by dsimp [CW]; positivity
  have hCR : 0 < CR := by dsimp [CR]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Λ u0 u1 v0 v1 hΛ hu hv hlenU hlenV Ω r φ Q ω hs bΩ br bp bw bF hr S E hS hE hφ hWU hWV hRU hRV
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  obtain ⟨bR,brem⟩ := hbound Λ Q hΛ hs.2.1 Ω r φ hs.2.2.1 cr hs.2.2.2.2.1 hs.2.2.2.2.2.1 hr bΩ br bp bw bF
  have ht := c3Hol_geometry_top_transport hu hv hs hr
  let W := E+ell*(K*S+B)
  let T := E+ell*(B*W+B)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hωforce (d : Bool) (p : ℝ × ℝ) (hp : p ∈ Q) :
      |-(pd Q (!d) φ p)*pd Q d (pd Q d (pd Q d φ)) p+omegaRemainder3 Λ Q d Ω r φ p| ≤ K*S+B := by
    have hfirst : |pd Q (!d) φ p| ≤ K := by simpa only [sub_zero] using (bp.pd_zero (!d)).zero p hp
    have hrem : |omegaRemainder3 Λ Q d Ω r φ p| ≤ B := by simpa only [sub_zero] using (brem d).1.zero p hp
    calc _ ≤ |pd Q (!d) φ p| *|pd Q d (pd Q d (pd Q d φ)) p|+|omegaRemainder3 Λ Q d Ω r φ p| := by
          simpa only [abs_mul,abs_neg] using abs_add_le
            (-(pd Q (!d) φ p)*pd Q d (pd Q d (pd Q d φ)) p) (omegaRemainder3 Λ Q d Ω r φ p)
      _ ≤ K*S+B := add_le_add (mul_le_mul hfirst (hφ d p hp) (abs_nonneg _) hK) hrem
  have hωsup : ∀ d : Bool, ∀ p ∈ Q, |pd Q d (pd Q d (pd Q d ω)) p| ≤ W := by
    intro d p hp
    cases d
    · exact transport_sup_of_bound (f := fun u => pd Q false (pd Q false (pd Q false ω)) (u,p.2))
        (E := E) (D := K*S+B) (ell := ell) (by positivity : 0 ≤ K*S+B) hlenU
        (fun u hu' => ht.2.1 (u,p.2) ⟨hu',hp.2⟩)
        (fun u hu' => by simpa only [Bool.not_false] using hωforce false (u,p.2) ⟨hu',hp.2⟩)
        (hWV p.2 hp.2) p.1 hp.1
    · exact transport_sup_of_bound (f := fun v => pd Q true (pd Q true (pd Q true ω)) (p.1,v))
        (E := E) (D := K*S+B) (ell := ell) (by positivity : 0 ≤ K*S+B) hlenV
        (fun v hv' => ht.1 (p.1,v) ⟨hp.1,hv'⟩)
        (fun v hv' => by simpa only [Bool.not_true] using hωforce true (p.1,v) ⟨hp.1,hv'⟩)
        (hWU p.1 hp.1) p.2 hp.2
  have hrforce (d : Bool) (p : ℝ × ℝ) (hp : p ∈ Q) :
      |radiusForcing Λ Ω r p*pd Q d (pd Q d (pd Q d ω)) p+radiusRemainder3 Λ Q d Ω r p| ≤ B*W+B := by
    have hbR : |radiusForcing Λ Ω r p| ≤ B := by simpa only [sub_zero] using bR.zero p hp
    have hrem : |radiusRemainder3 Λ Q d Ω r p| ≤ B := by simpa only [sub_zero] using (brem d).2.zero p hp
    calc _ ≤ |radiusForcing Λ Ω r p| *|pd Q d (pd Q d (pd Q d ω)) p|+|radiusRemainder3 Λ Q d Ω r p| := by
          simpa only [abs_mul] using abs_add_le
            (radiusForcing Λ Ω r p*pd Q d (pd Q d (pd Q d ω)) p) (radiusRemainder3 Λ Q d Ω r p)
      _ ≤ B*W+B := add_le_add (mul_le_mul hbR (hωsup d p hp) (abs_nonneg _) hB) hrem
  have hrsup : ∀ d : Bool, ∀ p ∈ Q, |pd Q d (pd Q d (pd Q d (pd Q d r))) p| ≤ T := by
    intro d p hp
    cases d
    · exact transport_sup_of_bound (f := fun u => pd Q false (pd Q false (pd Q false (pd Q false r))) (u,p.2))
        (E := E) (D := B*W+B) (ell := ell) (by positivity : 0 ≤ B*W+B) hlenU
        (fun u hu' => ht.2.2.2 (u,p.2) ⟨hu',hp.2⟩) (fun u hu' => hrforce false (u,p.2) ⟨hu',hp.2⟩)
        (hRV p.2 hp.2) p.1 hp.1
    · exact transport_sup_of_bound (f := fun v => pd Q true (pd Q true (pd Q true (pd Q true r))) (p.1,v))
        (E := E) (D := B*W+B) (ell := ell) (by positivity : 0 ≤ B*W+B) hlenV
        (fun v hv' => ht.2.2.1 (p.1,v) ⟨hp.1,hv'⟩) (fun v hv' => hrforce true (p.1,v) ⟨hp.1,hv'⟩)
        (hRU p.1 hp.1) p.2 hp.2
  have hsum : 1 ≤ 1+S+E := by linarith
  have hWC : W ≤ CW*(1+S+E) := by
    have hSt : S ≤ 1+S+E := by linarith
    have hEt : E ≤ 1+S+E := by linarith
    dsimp [W,CW]
    nlinarith [mul_le_mul_of_nonneg_left hSt (mul_nonneg hell hK),
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hell hB)]
  have hTC : T ≤ CR*(1+S+E) := by
    have hEt : E ≤ 1+S+E := by linarith
    have hWm := mul_le_mul_of_nonneg_left hWC (mul_nonneg hell hB)
    have hBm := mul_le_mul_of_nonneg_left hsum (mul_nonneg hell hB)
    dsimp [T,CR]
    nlinarith
  intro d p hp
  exact ⟨(hωsup d p hp).trans (hWC.trans (mul_le_mul_of_nonneg_right
    (by dsimp [C]; linarith : CW ≤ C) (by positivity))),
    (hrsup d p hp).trans (hTC.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith : CR ≤ C) (by positivity)))⟩

end CriticalCollapse.Upg277
