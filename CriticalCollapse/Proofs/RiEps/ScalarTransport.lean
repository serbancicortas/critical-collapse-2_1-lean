module

public import CriticalCollapse.Proofs.RiEps.ScalarCommutation
public import CriticalCollapse.Proofs.RiEps.Bondi
public import CriticalCollapse.Proofs.RiBoot.Transport

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.3, U3): apply the landed
centre transport theorem to the actual twice-u scalar jet. The commuted
equation, slice derivatives, and vanishing radius boundary term are
proved from finite C3 regularity and the source scalar equation. This
auxiliary takes a majorant for the uncommuted source products; it does
not assume the desired second-u scalar estimate. -/
theorem scalarWave_secondU_transport
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 2 r D) (hphi : ContDiffOn ℝ 3 phi D)
    (heq : ∀ q ∈ D,
      2*r q*partialU D (partialV D phi) q +
        partialU D r q*partialV D phi q + partialV D r q*partialU D phi q = 0)
    {u v M : ℝ} (huv : u ≤ v)
    (hsegment : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hr0 : r (u,u) = 0)
    (hP : ∀ t ∈ Icc u v, 1/4 ≤ partialV D r (u,t))
    (hsource : ∀ t ∈ Icc u v,
      |-3*partialU D r (u,t)*partialU D (partialV D phi) (u,t)-
        partialU D (partialU D r) (u,t)*partialV D phi (u,t)-
        partialU D (partialV D r) (u,t)*partialU D phi (u,t)| ≤ M) :
    |partialU D (partialU D phi) (u,v)| ≤ 4*M := by
  let Y := partialU D (partialU D phi)
  let H := fun t => -3*partialU D r (u,t)*partialU D (partialV D phi) (u,t)-
        partialU D (partialU D r) (u,t)*partialV D phi (u,t)-
        partialU D (partialV D r) (u,t)*partialU D phi (u,t)
  have hY : ContDiffOn ℝ 1 Y D :=
    contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hphi hD) hD
  have ht2 (t : ℝ) (ht : t ∈ Icc u v) :
      2*r (u,t)*partialV D Y (u,t)+partialV D r (u,t)*Y (u,t) = H t :=
    scalarWave_commutedU hD hclosure hr hphi heq (hsegment t ht)
  rcases eq_or_lt_of_le huv with h | hlt
  · subst v
    have h0 := ht2 u ⟨le_rfl,le_rfl⟩
    rw [hr0] at h0
    have hp := hP u ⟨le_rfl,le_rfl⟩
    have hpn : partialV D r (u,u) ≠ 0 := ne_of_gt (by linarith only [hp])
    have hval : Y (u,u) = H u/partialV D r (u,u) := by
      apply (eq_div_iff hpn).2
      nlinarith only [h0]
    rw [show partialU D (partialU D phi) (u,u) = Y (u,u) from rfl,hval]
    exact ((bcl_algebra (a := H u) (b := 0) (d := 0) (h := 0) (j := 0) hp).1).trans
      (mul_le_mul_of_nonneg_left (hsource u ⟨le_rfl,le_rfl⟩) (by norm_num))
  · have hs : u ∈ Icc u v := ⟨le_rfl,hlt.le⟩
    have hcont (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f D) :
        ContinuousOn (fun t => f (u,t)) (Icc u v) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn hsegment
    have hderiv (f : ℝ × ℝ → ℝ) (hf : DifferentiableOn ℝ f D)
        (t : ℝ) (ht : t ∈ Ioo u v) :
        HasDerivAt (fun s => f (u,s)) (partialV D f (u,t)) t := by
      have hh := (hf (u,t) (hsegment t ⟨ht.1.le,ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
        ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt hsegment
      exact hh.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h := RiBoot.rieTL_bound hlt hs (Or.inl rfl)
      (hcont r hr.continuousOn) hr0
      (hderiv r (hr.differentiableOn (by norm_num)))
      (fun t ht => hP t ⟨ht.1.le,ht.2.le⟩)
      (hcont Y hY.continuousOn)
      (fun t ht _ => (hderiv Y (hY.differentiableOn (by norm_num)) t ht).differentiableAt)
      (fun t ht _ => by
        rw [(hderiv Y (hY.differentiableOn (by norm_num)) t ht).deriv]
        simpa only [one_mul] using ht2 t ⟨ht.1.le,ht.2.le⟩)
      hsource
    simpa only [div_one] using h

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.3): the three products of G2
have the U3 weight. The r U X^s gain is retained in the two radius terms.
This algebraic helper is separate from the predecessor instantiations. -/
theorem scalarWave_secondU_source_bound
    {q ruu ruv pu pv puv B U X R : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hX : 1 ≤ X) (_hR : 0 ≤ R)
    (hq : |q| ≤ B) (hruu : |ruu| ≤ B*R) (hruv : |ruv| ≤ B*R)
    (hpu : |pu| ≤ B/U) (hpv : |pv| ≤ B/U*X^(1/2 : ℝ))
    (hpuv : |puv| ≤ B/U^2*X^(1/2 : ℝ))
    (hscale : R*U ≤ B) :
    |-3*q*puv-ruu*pv-ruv*pu| ≤
      (3*B^2+2*B^3)/U^2*X^(1/2 : ℝ) := by
  have hroot : 1 ≤ X^(1/2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hRbound : R ≤ B/U := (le_div_iff₀ hU).2 hscale
  have hruu2 := hruu.trans (mul_le_mul_of_nonneg_left hRbound hB)
  have hruv2 := hruv.trans (mul_le_mul_of_nonneg_left hRbound hB)
  have hpU : |pu| ≤ B/U*X^(1/2 : ℝ) :=
    hpu.trans (le_mul_of_one_le_right (by positivity) hroot)
  calc
    _ ≤ 3*|q| *|puv|+|ruu| *|pv|+|ruv| *|pu| := by
      have h1 := abs_sub (-3*q*puv) (ruu*pv)
      have h2 := abs_sub (-3*q*puv-ruu*pv) (ruv*pu)
      simp only [abs_mul,abs_neg,show |(3 : ℝ)| = 3 by norm_num] at h1 h2
      linarith only [h1,h2]
    _ ≤ 3*B*(B/U^2*X^(1/2 : ℝ))+
        (B*(B/U))*(B/U*X^(1/2 : ℝ))+(B*(B/U))*(B/U*X^(1/2 : ℝ)) := by gcongr
    _ = _ := by field_simp; ring

end CriticalCollapse.RiEps
