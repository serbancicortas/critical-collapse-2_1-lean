module

public import CriticalCollapse.Proofs.Upg277.ScalarLowForcing
public import CriticalCollapse.Proofs.GtChain176.ScalarHolder

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), scalar transport algebra
(619–622): bounded low-order coefficient and remainder
give a bound affine in the top edge value, on an interval of fixed length. -/
theorem linear_transport_sup_affine {a b ell B S : ℝ} {f A R : ℝ → ℝ}
    (hell : 0 ≤ ell) (hB : 0 ≤ B) (hS : 0 ≤ S) (hlen : b-a ≤ ell)
    (hf : ContinuousOn f (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hR : ContinuousOn R (Icc a b))
    (hAb : ∀ t ∈ Icc a b, |A t| ≤ B) (hRb : ∀ t ∈ Icc a b, |R t| ≤ B)
    (hedge : |f a| ≤ S)
    (hder : ∀ t ∈ Icc a b, HasDerivWithinAt f (A t*f t+R t) (Icc a b) t) :
    ∀ t ∈ Icc a b, |f t| ≤ ((1+ell*B)*Real.exp (B*ell))*(1+S) := by
  have hid := ctxHol_transport_identity ((hA.mul hf).add hR) hder
  have hs := ctxHol_linear_sup hf hA hR hB hB hAb hRb hedge hid
  intro t ht
  have he : Real.exp (B*(t-a)) ≤ Real.exp (B*ell) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB)
  have hlin : S+(b-a)*B ≤ (1+ell*B)*(1+S) := by
    nlinarith [mul_le_mul_of_nonneg_right hlen hB,mul_nonneg (mul_nonneg hell hB) hS]
  calc |f t| ≤ (S+(b-a)*B)*Real.exp (B*(t-a)) := hs t ht
    _ ≤ ((1+ell*B)*(1+S))*Real.exp (B*ell) :=
      mul_le_mul hlin he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Graph node C3-UPG(iv), pure third scalar suprema in the far
rectangle (619–622): the coefficient is fixed using
only the radius gap, side length, radius C3 cap and scalar C2 cap.
The top edge supremum enters affinely; no interior third-scalar or
fourth-radius cap is assumed. Classical high regularity is used only
to justify the commuted transport identity. -/
theorem c3Upg_scalar_pure_sup_low_uniform (r0 K ell : ℝ)
    (hr0 : 0 < r0) (hK : 0 ≤ K) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ u0 u1 v0 v1 : ℝ),
      u0 < u1 → v0 < v1 → u1-u0 ≤ ell → v1-v0 ≤ ell →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u0 u1 ×ˢ Icc v0 v1
      IsDoubleNullSolution 3 Λ Q Ω r φ →
      JetDist 3 Q r (fun _ => 0) K → JetDist 2 Q φ (fun _ => 0) K →
      (∀ p ∈ Q, r0 ≤ r p) → ∀ S : ℝ, 0 ≤ S →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true φ)) (u,v0)| ≤ S) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false φ)) (u0,v)| ≤ S) →
      ∀ d : Bool, ∀ p ∈ Q, |pd Q d (pd Q d (pd Q d φ)) p| ≤ C*(1+S) := by
  obtain ⟨B,hB,hbound⟩ := c3Upg_scalarForcing_low_uniform r0 K hr0 hK
  refine ⟨(1+ell*B)*Real.exp (B*ell),by positivity,?_⟩
  intro Λ u0 u1 v0 v1 hu hv hlenU hlenV Ω r φ Q hs br bp hr S hS hedgeU hedgeV
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr0.trans_le (hr p hp)
  have hreg := c3Hol_scalarRemainders_regular hs.2.1 cr cp hrad
  have ca (d : Bool) : ContinuousOn (scalarCoeff Q d r) Q :=
    (c3Hol_scalarCoeff_regular hs.2.1 cr hrad d).continuousOn
  have cf (d : Bool) : ContinuousOn (pd Q d (pd Q d (pd Q d φ))) Q :=
    (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 cp d) d) d).continuousOn
  have ab (d : Bool) (p : ℝ × ℝ) (hp : p ∈ Q) : |scalarCoeff Q d r p| ≤ B := by
    simpa only [sub_zero] using (hbound Q hs.2.1 r φ cr cp br bp hr d).1.zero p hp
  have rb (d : Bool) (p : ℝ × ℝ) (hp : p ∈ Q) : |scalarRemainder3 Q d r φ p| ≤ B := by
    simpa only [sub_zero] using (hbound Q hs.2.1 r φ cr cp br bp hr d).2.zero p hp
  have ht := c3Hol_scalar_top_transport hu hv hs hrad
  intro d p hp
  cases d
  · have hc {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f Q) :
        ContinuousOn (fun u => f (u,p.2)) (Icc u0 u1) :=
      hf.comp (by fun_prop) (fun u hu => ⟨hu,hp.2⟩)
    exact linear_transport_sup_affine hell hB hS hlenU (hc (cf false)) (hc (ca false))
      (hc (hreg.2 false).2.continuousOn) (fun u hu => ab false _ ⟨hu,hp.2⟩)
      (fun u hu => rb false _ ⟨hu,hp.2⟩) (hedgeV p.2 hp.2)
      (fun u hu => ht.2 (u,p.2) ⟨hu,hp.2⟩) p.1 hp.1
  · have hc {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f Q) :
        ContinuousOn (fun v => f (p.1,v)) (Icc v0 v1) :=
      hf.comp (by fun_prop) (fun v hv => ⟨hp.1,hv⟩)
    exact linear_transport_sup_affine hell hB hS hlenV (hc (cf true)) (hc (ca true))
      (hc (hreg.2 true).2.continuousOn) (fun v hv => ab true _ ⟨hp.1,hv⟩)
      (fun v hv => rb true _ ⟨hp.1,hv⟩) (hedgeU p.1 hp.1)
      (fun v hv => ht.1 (p.1,v) ⟨hp.1,hv⟩) p.2 hp.2

end CriticalCollapse.Upg277
