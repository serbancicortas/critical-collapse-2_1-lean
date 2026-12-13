module

public import CriticalCollapse.Proofs.Rij276.CentreWeighted
public import CriticalCollapse.Proofs.Rij276.IntegratedKernels

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull Rij276 CentreExt

/-- R63B-4 K1d (RR-63B-STEPS L203, arXiv v1 L.1196): integrate the weighted
wave majorant along an entire outgoing null segment. The endpoint at the
centre is accounted for by the C0 scalar bound, including the quotient
in the derivative of the weighted scalar. -/
theorem r63b4_outgoingWeightedTransport {D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} {u v d H B M : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hd : d < 1) (hH : 0 ≤ H) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hclose : ∀ t ∈ Ioo u v, (u,t) ∈ closure (interior D))
    (hr0 : r (u,u) = 0)
    (hrows : ∀ t ∈ Icc u v, (t-u)/4 ≤ r (u,t) ∧ r (u,t) ≤ 3*(t-u)/4 ∧
      |f (u,t)| ≤ B*H*r (u,t) ∧ |partialU D r (u,t)| ≤ M)
    (hzero : ∀ q ∈ D, r q = 0 → f q = 0)
    (hW : ∀ t ∈ Ioo u v,
      |partialU D (partialV D (fun q => Real.sqrt (r q)*f q)) (u,t)| ≤
        B*(Real.sqrt (r (u,t))*(|u|/|t|)^d + H/Real.sqrt (r (u,t)))) :
    |partialU D (fun q => Real.sqrt (r q)*f q) (u,v)| ≤
      (2*B/(1-d))*Real.sqrt (r (u,v))*|u| + 8*B*Real.sqrt (r (u,v))*H := by
  let W := fun q => Real.sqrt (r q)*f q
  have hRv := (hrows v ⟨huv,le_rfl⟩).1
  have hR : 0 ≤ r (u,v) := by linarith only [hRv,huv]
  have hRadius (t : ℝ) (ht : t ∈ Icc u v) : 0 ≤ r (u,t) := by
    linarith only [(hrows t ht).1,ht.1]
  have hz := sqrtProduct_partialU hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
    (hseg u ⟨le_rfl,huv⟩) (hzero (u,u) (hseg u ⟨le_rfl,huv⟩))
  have hZU : partialU D W (u,u) = 0 := by
    change partialU D (fun q => Real.sqrt (r q)*f q) (u,u) = 0
    rw [hz,hr0]
    simp
  have hCont := sqrtProduct_expr_continuousOn (hr.continuousOn.comp (by fun_prop) hseg)
    (hf.continuousOn.comp (by fun_prop) hseg)
    ((contDiffOn_partialU (n := 1) hr hD).continuousOn.comp (by fun_prop) hseg)
    ((contDiffOn_partialU (n := 1) hf hD).continuousOn.comp (by fun_prop) hseg)
    (mul_nonneg hB hH) hM hRadius
    (fun t ht => (hrows t ht).2.2.1) (fun t ht => (hrows t ht).2.2.2)
  have hTrace : ContinuousOn (fun t => partialU D W (u,t)) (Icc u v) := hCont.congr (fun t ht =>
    sqrtProduct_partialU hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num)) (hseg t ht) (hzero _ (hseg t ht)))
  have hrp (t : ℝ) (ht : t ∈ Ioo u v) : 0 < r (u,t) := by
    linarith only [(hrows t ⟨ht.1.le,ht.2.le⟩).1,ht.1]
  have hDifferentiable (t : ℝ) (ht : t ∈ Ioo u v) :
      DifferentiableWithinAt ℝ (partialU D W) D (u,t) :=
    (sqrtProduct_partials_differentiable hD hr hf (hseg t ⟨ht.1.le,ht.2.le⟩) (hrp t ht)).1
  have hKernel (t : ℝ) (ht : t ∈ Ioo u v) :
      |partialV D (partialU D W) (u,t)| ≤
        (2*B)*Real.sqrt (r (u,v))*(|u|/|t|)^d+2*B*H*(t-u)^(-(1:ℝ)/2) := by
    have ht' : t ∈ Icc u v := ⟨ht.1.le,ht.2.le⟩
    have hqt := hseg t ht'
    have hcomm := partialUV_comm_withinAt hD hqt
      (((hr _ hqt).sqrt (hrp t ht).ne').mul (hf _ hqt)) (hclose t ht)
    change partialU D (partialV D W) (u,t) = partialV D (partialU D W) (u,t) at hcomm
    rw [← hcomm]
    have hRatio : 0 ≤ (|u|/|t|)^d := by positivity
    have hr4 : r (u,t) ≤ 4*r (u,v) := by
      linarith only [(hrows t ht').2.1,hRv,ht.2,hR]
    have hsqrt : Real.sqrt (r (u,t)) ≤ 2*Real.sqrt (r (u,v)) := by
      have hh := Real.sqrt_le_sqrt hr4
      have h4 : Real.sqrt 4 = 2 := by norm_num
      rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),h4] at hh
    have hInv := inverse_sqrt_radius_bound (sub_pos.mpr ht.1) (hrows t ht').1
    calc
      _ ≤ B*(Real.sqrt (r (u,t))*(|u|/|t|)^d+H/Real.sqrt (r (u,t))) := hW t ht
      _ ≤ B*((2*Real.sqrt (r (u,v)))*(|u|/|t|)^d+H*(2*(t-u)^(-(1:ℝ)/2))) := by
        rw [div_eq_mul_one_div H]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hsqrt hRatio) (mul_le_mul_of_nonneg_left hInv hH)) hB
      _ = _ := by ring
  have hbnd := outgoing_weighted_kernel_integral huv hv hR
    (A := 2*B) (B := B) (H := H) (by positivity) hB hH hd (by linarith only [hRv])
  have hIntegral := outgoing_null_majorant huv hTrace hseg hDifferentiable hKernel hbnd.1
  rw [hZU,sub_zero] at hIntegral
  exact hIntegral.trans hbnd.2

end CriticalCollapse.RrChainA
