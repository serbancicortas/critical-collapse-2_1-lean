module

public import CriticalCollapse.Proofs.Ria279.C2Commute
public import CriticalCollapse.Proofs.Rij276.SqrtCalculus
public import CriticalCollapse.Proofs.Rij276.NullMajorants

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull Rij276

/-- Graph node C2PHI-MAIN, C2a/C2b (C2PHI-I L370–426):
the v-commuted scalar equation gives a nonsingular transport identity
for sqrt(r)*d_v^2 f off Gamma. All regularity remains on D. -/
theorem c2phiMain_secondTransport {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hf : ContDiffOn ℝ 3 f D)
    (he : EqOn (fun q => 2*r q*partialU D (partialV D f) q)
      (fun q => F q-partialU D r q*partialV D f q-partialV D r q*partialU D f q) D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hcl : p ∈ closure (interior D))
    (hrp : 0 < r p) (hF : DifferentiableWithinAt ℝ F D p) :
    partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p =
      (partialV D F p-3*partialV D r p*partialU D (partialV D f) p-
        partialU D (partialV D r) p*partialV D f p-
        partialV D (partialV D r) p*partialU D f p)/(2*Real.sqrt (r p)) := by
  have dr := hr.differentiableOn (by norm_num) p hp
  have hfv2 := contDiffOn_partialV (n := 2) hf hD
  have hfvv1 := contDiffOn_partialV (n := 1) hfv2 hD
  have dC := hfvv1.differentiableOn (by norm_num) p hp
  have hh := c2phiMain_commutedWave hD hr hf he hp hcl hF
  have hS : 0 < Real.sqrt (r p) := Real.sqrt_pos.mpr hrp
  have hSq := Real.sq_sqrt hrp.le
  rw [partialU_mul (hD p hp) (dr.sqrt hrp.ne') dC,partialU_sqrt (hD p hp) dr hrp.ne']
  rw [← hSq] at hh
  field_simp
  linear_combination hh

/-- Graph node C2PHI-MAIN, C2a integration (C2PHI-I L372–399):
transport control of sqrt(r)*d_v^2 f gives the exact linear radius
weight for d_v^2 f. Its centre value follows from continuity and r=0;
no derivative of sqrt(r) at Gamma is required. -/
theorem c2phiMain_second_of_transport {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u v R T H : ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (huv : u ≤ v) (hT : 0 ≤ T) (hH : 0 ≤ H) (hR : 0 < R)
    (hseg : ∀ s ∈ Icc u v, (s,v) ∈ D)
    (hrp : r (u,v) = R) (hrz : r (v,v) = 0)
    (hrpos : ∀ s ∈ Ioo u v, 0 < r (s,v))
    (hgap : v-u ≤ 4*R)
    (hbound : ∀ s ∈ Ioo u v,
      |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) (s,v)| ≤
        H*Real.sqrt R*T) :
    |partialV D (partialV D f) (u,v)| ≤ 4*H*R*T := by
  have hfv2 := contDiffOn_partialV (n := 2) hf hD
  have hfvv1 := contDiffOn_partialV (n := 1) hfv2 hD
  have hc : ContinuousOn (fun s => Real.sqrt (r (s,v))*partialV D (partialV D f) (s,v)) (Icc u v) :=
    ((hr.continuousOn.comp (by fun_prop) hseg).sqrt).mul
      (hfvv1.continuousOn.comp (by fun_prop) hseg)
  have hd (s : ℝ) (hs : s ∈ Ioo u v) :
      DifferentiableWithinAt ℝ (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) D (s,v) :=
    ((hr.differentiableOn (by norm_num) _ (hseg s ⟨hs.1.le,hs.2.le⟩)).sqrt (hrpos s hs).ne').mul
      (hfvv1.differentiableOn (by norm_num) _ (hseg s ⟨hs.1.le,hs.2.le⟩))
  have hh := incoming_null_majorant huv hc hseg hd hbound intervalIntegrable_const
  rw [hrp,hrz,Real.sqrt_zero,zero_mul,sub_zero,abs_mul,abs_of_pos (Real.sqrt_pos.mpr hR),
    intervalIntegral.integral_const] at hh
  simp only [smul_eq_mul] at hh
  have hm := mul_le_mul_of_nonneg_right hgap (show 0 ≤ H*Real.sqrt R*T by positivity)
  have hh' : Real.sqrt R*|partialV D (partialV D f) (u,v)| ≤ Real.sqrt R*(4*H*R*T) := by
    nlinarith only [hh,hm]
  exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hR)).mp hh'

end CriticalCollapse.Ria279
