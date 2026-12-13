module

public import CriticalCollapse.Proofs.Rij276.IntegratedKernels
public import CriticalCollapse.Proofs.Rij276.CentreWeighted

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull Rij276 CentreExt

/-- The K1e incoming transport estimate on the segment ending at
`min v (uEps eps)`. The positive majorant is integrated up to the
centre as an upper bound, and the actual endpoint value is retained. -/
theorem r63b4_incomingWeightedTransport {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    {u b v R B H X : ℝ} (hub : u ≤ b) (hbv : b ≤ v)
    (hv : v < 0) (hR : 0 ≤ R) (hB : 0 ≤ B) (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hgap : v-u ≤ 4*R)
    (hcont : ContinuousOn (fun s => g (s,v)) (Icc u b))
    (hseg : ∀ s ∈ Icc u b, (s,v) ∈ D)
    (hd : ∀ s ∈ Ioo u b, DifferentiableWithinAt ℝ g D (s,v))
    (hkernel : ∀ s ∈ Ioo u b,
      |partialU D g (s,v)| ≤ (2*B)*Real.sqrt R*X+2*B*H*(v-s)^(-(1:ℝ)/2)) :
    |g (u,v)| ≤ |g (b,v)| + ((2*B)*Real.sqrt R*X*|u|+8*B*Real.sqrt R*H) := by
  let K (s : ℝ) := (2*B)*Real.sqrt R*X+2*B*H*(v-s)^(-(1:ℝ)/2)
  have huv := hub.trans hbv
  obtain ⟨hInt,hBound⟩ := incoming_weighted_kernel_integral
    (A := 2*B) huv hv hR (by positivity) hB hH hX hgap
  have hInt' : IntervalIntegrable K volume u b := hInt.mono_set
    (by rw [uIcc_of_le hub,uIcc_of_le huv]; exact Icc_subset_Icc_right hbv)
  have hDeriv (s : ℝ) (hs : s ∈ Ioo u b) :
      HasDerivAt (fun t => g (t,v)) (partialU D g (s,v)) s := by
    have hPath : HasDerivWithinAt (fun t : ℝ => (t,v)) ((1:ℝ),0) (Icc u b) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
    exact ((hd s hs).hasFDerivWithinAt.comp_hasDerivWithinAt s hPath hseg).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hEstimate := norm_sub_le_integral_of_norm_deriv_le_of_le hub hcont
    (fun s hs => (hDeriv s hs).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun s hs => by rw [(hDeriv s hs).deriv,Real.norm_eq_abs]; exact hkernel s hs)
    hInt'
  rw [Real.norm_eq_abs,abs_sub_comm] at hEstimate
  have hExtend : (∫ s in u..b, K s) ≤ ∫ s in u..v, K s :=
    intervalIntegral.integral_mono_interval le_rfl hub hbv
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs => by
        dsimp [K]
        exact add_nonneg (by positivity)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))) hInt
  calc
    |g (u,v)| ≤ |g (u,v)-g (b,v)|+|g (b,v)| := by
      simpa only [sub_add_cancel] using abs_add_le (g (u,v)-g (b,v)) (g (b,v))
    _ ≤ _ := by
      linarith only [hEstimate.trans (hExtend.trans hBound)]

/-- K1e for the weighted scalar. The transport starts on the closed
centre segment or at the outgoing cone. The latter uses the T2-4
endpoint value separately from the bulk estimate. -/
theorem r63b4_incomingWeightedScalar {D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} {u b v d δ B M : ℝ} (hub : u ≤ b) (hbv : b ≤ v)
    (hv : v < 0) (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hseg : ∀ s ∈ Icc u b, (s,v) ∈ D)
    (hrows : ∀ s ∈ Icc u b, (v-s)/4 ≤ r (s,v) ∧ r (s,v) ≤ 3*(v-s)/4 ∧
      |f (s,v)| ≤ B*|s|^δ*r (s,v) ∧ |partialV D r (s,v)| ≤ M)
    (hzero : ∀ q ∈ D, r q = 0 → f q = 0)
    (hW : ∀ s ∈ Ioo u b,
      |partialU D (partialV D (fun q => Real.sqrt (r q)*f q)) (s,v)| ≤
        B*(Real.sqrt (r (s,v))*(|s|/|v|)^d + |s|^δ/Real.sqrt (r (s,v)))) :
    let W := fun q => Real.sqrt (r q)*f q
    |partialV D W (u,v)| ≤ |partialV D W (b,v)| +
      ((2*B)*Real.sqrt (r (u,v))*(|u|/|v|)^d*|u| + 8*B*Real.sqrt (r (u,v))*|u|^δ) := by
  intro W
  have huv := hub.trans hbv
  have hRu := (hrows u ⟨le_rfl,hub⟩).1
  have hR : 0 ≤ r (u,v) := by linarith only [hRu,huv]
  have hS (s : ℝ) (hs : s ∈ Icc u b) : 0 ≤ r (s,v) := by
    linarith only [(hrows s hs).1,hs.2.trans hbv]
  have hAbs (s : ℝ) (hs : s ∈ Icc u b) : |s| ≤ |u| := by
    rw [abs_of_neg (hs.2.trans_lt (hbv.trans_lt hv)),abs_of_neg (huv.trans_lt hv)]
    exact neg_le_neg hs.1
  have hValue (s : ℝ) (hs : s ∈ Icc u b) : |f (s,v)| ≤ (B*|u|^δ)*r (s,v) := by
    apply (hrows s hs).2.2.1.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hAbs s hs) hδ) hB) (hS s hs)
  have hc := sqrtProduct_expr_continuousOn (hr.continuousOn.comp (by fun_prop) hseg)
    (hf.continuousOn.comp (by fun_prop) hseg)
    ((contDiffOn_partialV (n := 1) hr hD).continuousOn.comp (by fun_prop) hseg)
    ((contDiffOn_partialV (n := 1) hf hD).continuousOn.comp (by fun_prop) hseg)
    (show 0 ≤ B*|u|^δ by positivity) hM hS hValue
    (fun s hs => (hrows s hs).2.2.2)
  have hTrace : ContinuousOn (fun s => partialV D W (s,v)) (Icc u b) :=
    hc.congr (fun s hs => sqrtProduct_partialV hD (hr.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hseg s hs) (hzero _ (hseg s hs)))
  apply r63b4_incomingWeightedTransport hub hbv hv hR hB (by positivity) (by positivity)
    (by linarith only [hRu]) hTrace hseg
  · intro s hs
    have hs' : s ∈ Icc u b := ⟨hs.1.le,hs.2.le⟩
    have hRpos : 0 < r (s,v) := by linarith only [(hrows s hs').1,hs.2.trans_le hbv]
    exact (sqrtProduct_partials_differentiable hD hr hf (hseg s hs') hRpos).2
  · intro s hs
    have hs' : s ∈ Icc u b := ⟨hs.1.le,hs.2.le⟩
    have hr4 : r (s,v) ≤ 4*r (u,v) := by
      linarith only [(hrows s hs').2.1,hRu,hs.1,hR]
    have hroot := Real.sqrt_le_sqrt hr4
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] at hroot
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ |s|/|v|)
      (div_le_div_of_nonneg_right (hAbs s hs') (abs_nonneg v)) hd
    have hinv := inverse_sqrt_radius_bound (sub_pos.mpr (hs.2.trans_le hbv)) (hrows s hs').1
    have hfirst := mul_le_mul hroot hpow (by positivity : 0 ≤ (|s|/|v|)^d) (by positivity)
    have hsecond := mul_le_mul
      (Real.rpow_le_rpow (abs_nonneg _) (hAbs s hs') hδ) hinv (by positivity) (by positivity)
    calc
      _ ≤ B*(Real.sqrt (r (s,v))*(|s|/|v|)^d+|s|^δ/Real.sqrt (r (s,v))) := hW s hs
      _ ≤ B*(2*Real.sqrt (r (u,v))*(|u|/|v|)^d+|u|^δ*(2*(v-s)^(-(1:ℝ)/2))) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add hfirst (by simpa only [div_eq_mul_one_div (|s|^δ)] using hsecond)) hB
      _ = _ := by ring

-- The algebra is the same for the two first partial derivatives.
private theorem scalarDerivative_abs_of_weighted {R f df dr W H B E M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hf : |f| ≤ E*(R*H)) (hdr : |dr| ≤ M)
    (hW : |W| ≤ B*Real.sqrt R*H)
    (hProduct : W = Real.sqrt R*df + dr*f/(2*Real.sqrt R)) :
    |df| ≤ (B+M*E/2)*H := by
  let S := Real.sqrt R
  have hS : 0 < S := Real.sqrt_pos.mpr hR
  have hSS : S^2 = R := Real.sq_sqrt hR.le
  have hErr : |dr*f/(2*S)| ≤ (M*E/2)*S*H := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*S)]
    apply (div_le_iff₀ (by positivity : 0 < 2*S)).2
    rw [show (M*E/2)*S*H*(2*S) = M*(E*(S^2*H)) by ring,hSS]
    exact mul_le_mul hdr hf (abs_nonneg f) hM
  have h := abs_sub W (dr*f/(2*S))
  rw [show W-dr*f/(2*S) = S*df by linarith only [hProduct],abs_mul,abs_of_pos hS] at h
  apply le_of_mul_le_mul_left _ hS
  nlinarith only [h,hErr,hW]

/-- R63B-4 K1f, off-centre back-conversion of the two first scalar
derivatives from the weighted bounds. The scalar value estimate accounts
for the derivative that falls on the radius. -/
theorem r63b4_scalarDerivativeBackConversion {D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {HU HV E M B : ℝ}
    (hp : p ∈ D) (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 1 r D) (hf : ContDiffOn ℝ 1 f D)
    (hR : 0 < r p) (hUV : HU ≤ HV) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hValue : |f p| ≤ E*(r p*HU))
    (hrU : |partialU D r p| ≤ M) (hrV : |partialV D r p| ≤ M)
    (hU : |partialU D (fun q => Real.sqrt (r q)*f q) p| ≤ B*Real.sqrt (r p)*HU)
    (hV : |partialV D (fun q => Real.sqrt (r q)*f q) p| ≤ B*Real.sqrt (r p)*HV) :
    |partialU D f p| ≤ (B+M*E/2)*HU ∧ |partialV D f p| ≤ (B+M*E/2)*HV := by
  have hzero : r p = 0 → f p = 0 := fun h => (hR.ne' h).elim
  have hValueV := hValue.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUV hR.le) hE)
  exact ⟨scalarDerivative_abs_of_weighted hR hM hValue hrU hU
    (sqrtProduct_partialU hD hr hf hp hzero),
    scalarDerivative_abs_of_weighted hR hM hValueV hrV hV
      (sqrtProduct_partialV hD hr hf hp hzero)⟩

end CriticalCollapse.RrChainA
