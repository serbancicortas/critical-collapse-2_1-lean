module

public import CriticalCollapse.Proofs.Energy2.EnergyIdentity
public import CriticalCollapse.Proofs.Ri211.IntegralTools

@[expose] public section
namespace CriticalCollapse.Cond

open Set DoubleNull

set_option autoImplicit false

/-- A bound for the mixed derivative integrates to a bound for the incoming
derivative when its trace at the centre vanishes. -/
theorem regionIEpsilon_incoming_of_mixed
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u v : ℝ} {w : ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hClose : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) (huv : u ≤ v)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hzero : partialU D f (u,u) = 0)
    (hw : ContinuousOn w (Icc u v))
    (hbound : ∀ t ∈ Icc u v, |partialU D (partialV D f) (u,t)| ≤ w t) :
    |partialU D f (u,v)| ≤ ∫ t in u..v, w t := by
  have hu := contDiffOn_partialU (n := 1) hf hD
  have hCont := ((contDiffOn_partialV (n := 0) (by simpa using hu) hD).continuousOn.comp
    (by fun_prop : ContinuousOn (fun t : ℝ => (u,t)) (Icc u v)) hseg).abs
  have hFTC := Energy2.integral_partialV_segment hD hu
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hzero, sub_zero] at hFTC
  calc
    _ ≤ ∫ t in u..v, |partialV D (partialU D f) (u,t)| := by
      rw [← hFTC]
      exact intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ _ := intervalIntegral.integral_mono_on huv (hCont.intervalIntegrable_of_Icc huv)
      (hw.intervalIntegrable_of_Icc huv) fun t ht => by
        rw [← partialU_partialV_comm hf hD (hseg t ht) (hClose (hseg t ht))]
        exact hbound t ht

/-- The outgoing radius lower bound controls the length of a centre segment
and gives the endpoint radius as an upper bound on every intermediate radius. -/
theorem regionIEpsilon_radiusSegment
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {u v : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (huv : u ≤ v) (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hr0 : r (u,u) = 0) (hRv : ∀ p ∈ D, 1/2 ≤ partialV D r p) :
    v-u ≤ 2*r (u,v) ∧ ∀ t ∈ Icc u v, r (u,t) ≤ r (u,v) := by
  have integralLower {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc u v) :
      (b-a)/2 ≤ r (u,b)-r (u,a) := by
    have hseg' := fun t ht => hseg t (hsub ht)
    have hcont := (contDiffOn_partialV (n := 1) hr hD).continuousOn.comp
      (by fun_prop : ContinuousOn (fun t : ℝ => (u,t)) (Icc a b)) hseg'
    have H := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := (1/2 : ℝ))) (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab)
      (fun t ht => hRv _ (hseg' t ht))
    have hFTC := Energy2.integral_partialV_segment hD (hr.of_le (by norm_num))
      (a := a) (b := b) (u := u) (by simpa only [uIcc_of_le hab] using hseg')
    rw [intervalIntegral.integral_const, smul_eq_mul, Function.comp_def, hFTC] at H
    linarith
  refine ⟨?_, ?_⟩
  · have H := integralLower huv (Subset.rfl)
    rw [hr0, sub_zero] at H
    linarith
  · intro t ht
    have H := integralLower ht.2 (fun x hx => ⟨ht.1.trans hx.1,hx.2⟩)
    linarith only [H,ht.2]

/-- The integrable power of the mixed scalar bound gives the second
radius weight for the incoming scalar derivative. -/
theorem regionIEpsilon_incoming_scalar
    {D : Set (ℝ × ℝ)} {f r : ℝ × ℝ → ℝ} {u v K a : ℝ}
    (hD : UniqueDiffOn ℝ D) (hClose : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) (huv : u ≤ v) (hv : v < 0)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hzero : partialU D f (u,u) = 0)
    (hK : 0 ≤ K) (ha : (1/4 : ℝ) ≤ a)
    (hr : 0 ≤ r (u,v)) (hmono : ∀ t ∈ Icc u v, r (u,t) ≤ r (u,v))
    (hbound : ∀ t ∈ Icc u v,
      |partialU D (partialV D f) (u,t)| ≤ K*r (u,t)*|u|^a*|t|^(-a-1)) :
    |partialU D f (u,v)| ≤ 4*K*r (u,v)*|u|^a*|v|^(-a) := by
  let A := K*r (u,v)*|u|^a
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hPow : ContinuousOn (fun t : ℝ => |t|^(-a-1)) (Icc u v) :=
    continuous_abs.continuousOn.rpow_const
      (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
  have h := regionIEpsilon_incoming_of_mixed hD hClose hf huv hseg hzero
    (hPow.const_mul A) (fun t ht =>
      (hbound t ht).trans (by dsimp [A]; gcongr; exact hmono t ht))
  rw [intervalIntegral.integral_const_mul] at h
  have ha0 : 0 < a := by linarith
  refine h.trans ?_
  calc
    _ ≤ A*(|v|^(-a)/a) :=
      mul_le_mul_of_nonneg_left (Ri211.integral_negative_power huv hv ha0) hA
    _ ≤ A*(|v|^(-a)*4) := by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (inv_le_iff_one_le_mul₀ ha0).2 (by linarith)
    _ = _ := by dsimp [A]; ring

/-- Integrating the mixed radius derivative adds a factor of the
endpoint radius to the incoming radius weight. -/
theorem regionIEpsilon_incoming_radius
    {D : Set (ℝ × ℝ)} {f r : ℝ × ℝ → ℝ} {u v K s : ℝ}
    (hD : UniqueDiffOn ℝ D) (hClose : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) (huv : u ≤ v) (hv : v < 0)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hzero : partialU D f (u,u) = 0)
    (hK : 0 ≤ K) (hs : 0 ≤ s) (hr : 0 ≤ r (u,v))
    (hgap : v-u ≤ 2*r (u,v)) (hmono : ∀ t ∈ Icc u v, r (u,t) ≤ r (u,v))
    (hbound : ∀ t ∈ Icc u v,
      |partialU D (partialV D f) (u,t)| ≤ K*r (u,t)*|u/t|^s) :
    |partialU D f (u,v)| ≤ 2*K*(r (u,v))^2*|u/v|^s := by
  have h := regionIEpsilon_incoming_of_mixed hD hClose hf huv hseg hzero
    (continuousOn_const (c := K*r (u,v)*|u/v|^s)) (fun t ht => by
      have hX : |u/t|^s ≤ |u/v|^s := by
        rw [abs_div, abs_div, abs_of_neg (ht.2.trans_lt hv), abs_of_neg hv]
        exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (neg_pos.mpr (ht.2.trans_lt hv)).le)
          (div_le_div_of_nonneg_left (abs_nonneg _) (neg_pos.mpr hv) (neg_le_neg ht.2)) hs
      exact (hbound t ht).trans (by gcongr; exact hmono t ht))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  calc
    _ ≤ (v-u)*(K*r (u,v)*|u/v|^s) := h
    _ ≤ (2*r (u,v))*(K*r (u,v)*|u/v|^s) := mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = _ := by ring

end CriticalCollapse.Cond
