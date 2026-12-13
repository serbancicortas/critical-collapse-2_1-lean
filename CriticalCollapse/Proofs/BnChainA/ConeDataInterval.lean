module

public import CriticalCollapse.Proofs.EpsChainA.BackgroundData

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set

/-- Graph node BN-02(ii) (TeX L.2322–2328):
the prescribed exterior one-dimensional Ray ODE propagates the quotient-lapse
identity from its actual matching point through the entire closed interval.
No perturbed spacetime solution is required. -/
theorem bn02_interval_lapse_formula {D : Set (ℝ × ℝ)} {Λ u a b ε : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {O : ℝ → ℝ}
    (hab : a < b) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcone : ∀ v ∈ Icc a b, (u,v) ∈ D)
    (hpos : ∀ v ∈ Icc a b, 0 < partialV D r (u,v))
    (hO : ∀ v ∈ Icc a b, 0 < O v)
    (hODE : ∀ v ∈ Icc a b, HasDerivWithinAt (fun t => Real.log (O t))
      (Eps290.exteriorLapseCoefficient a b ε (fun t => r (u,t)) (fun t => φ (u,t)) v)
      (Icc a b) v)
    (hinit : Real.log (O a/partialV D r (u,a)) =
      (1-ε)^2*Real.log (Ω (u,a)/partialV D r (u,a))+ε*(2-ε)*Real.log 2) :
    ∀ v ∈ Icc a b,
      Real.log (O v/partialV D r (u,v)) =
        (1-ε)^2*Real.log (Ω (u,v)/partialV D r (u,v))+ε*(2-ε)*Real.log 2 := by
  let I := Icc a b
  have hI := uniqueDiffOn_Icc hab
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV hr hs.2.1
  have dr (v : ℝ) (hv : v ∈ I) :
      derivWithin (fun t => r (u,t)) I v = partialV D r (u,v) :=
    (B0.hasDerivWithinAt_vslice (hr.differentiableOn (by norm_num) _ (hcone v hv))
      hcone).derivWithin (hI v hv)
  have dp (v : ℝ) (hv : v ∈ I) :
      derivWithin (fun t => φ (u,t)) I v = partialV D φ (u,v) :=
    (B0.hasDerivWithinAt_vslice (hs.2.2.2.2.1.differentiableOn (by norm_num) _ (hcone v hv))
      hcone).derivWithin (hI v hv)
  have dd (v : ℝ) (hv : v ∈ I) :
      iteratedDerivWithin 2 (fun t => r (u,t)) I v = partialV D (partialV D r) (u,v) := by
    have he : EqOn (derivWithin (fun t => r (u,t)) I) (fun t => partialV D r (u,t)) I :=
      fun v hv => dr v hv
    rw [show (2:ℕ)=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
    rw [derivWithin_congr he (he hv)]
    exact (B0.hasDerivWithinAt_vslice
      (hrv.differentiableOn (by norm_num) _ (hcone v hv)) hcone).derivWithin (hI v hv)
  have dLog (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt
      (fun s => Real.log (O s/partialV D r (u,s)))
      ((1-ε)^2*(r (u,t)*(partialV D φ (u,t))^2/partialV D r (u,t))) (Icc a b) t := by
    have h1 := hODE t ht
    have h2 := (GammaCe.trace_hasDerivWithinAt hcone
      (hrv.differentiableOn (by norm_num) _ (hcone t ht))).log (hpos t ht).ne'
    have heq : EqOn (fun s => Real.log (O s/partialV D r (u,s)))
        (fun s => Real.log (O s)-Real.log (partialV D r (u,s))) (Icc a b) := by
      intro s hs'
      exact Real.log_div (hO s hs').ne' (hpos s hs').ne'
    have hd := (h1.sub h2).congr_of_mem (fun s hs' => heq hs') ht
    apply hd.congr_deriv
    simp only [Eps290.exteriorLapseCoefficient]
    rw [dr t ht,dp t ht]
    have hdd := dd t ht
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] at hdd
    rw [hdd]
    ring
  have dRight (t : ℝ) (ht : t ∈ Icc a b) :=
    ((GammaCe.solution_logGamma_derivative hs hcone hpos ht).const_mul ((1-ε)^2)).add_const
      (ε*(2-ε)*Real.log 2)
  have eq := eq_of_has_deriv_right_eq
    (fun t ht => (dLog t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => (dRight t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => (dLog t ht).continuousWithinAt)
    (fun t ht => (dRight t ht).continuousWithinAt) hinit
  exact eq

end CriticalCollapse.BnChainA
