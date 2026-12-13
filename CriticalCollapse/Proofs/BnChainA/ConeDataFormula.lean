module

public import CriticalCollapse.Proofs.EpsChainA.BackgroundData
public import CriticalCollapse.Proofs.BnChainA.ConeRayIdentity

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BN-02(ii) (TeX L.2311–2317):
the unique prescribed one-dimensional lapse ODE gives the actual logarithmic
gamma identity on the entire original cone. The background field solves the
frozen system; a perturbed spacetime solution and an initial gamma identity
are not assumed. All trace derivatives remain within their original domains. -/
theorem bn02_interior_lapse_formula {D : Set (ℝ × ℝ)} {Λ a ε : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {O : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcone : ∀ v ∈ Ico a 0, (a,v) ∈ D)
    (hpos : ∀ v ∈ Ico a 0, 0 < partialV D r (a,v))
    (hΩ0 : Ω (a,a)=1) (hr0 : partialV D r (a,a)=1/2)
    (hO : ∀ v ∈ Ico a 0, 0 < O v) (hO0 : O a=1)
    (hODE : ∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (O t))
      (Eps290.interiorLapseCoefficient a ε (fun t => r (a,t)) (fun t => φ (a,t)) v)
      (Ico a 0) v) :
    ∀ v ∈ Ico a 0,
      Real.log (O v/partialV D r (a,v)) =
        (1-ε)^2*Real.log (Ω (a,v)/partialV D r (a,v))+ε*(2-ε)*Real.log 2 := by
  let I := Ico a 0
  have hI := uniqueDiffOn_Ico a 0
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV hr hs.2.1
  have dr (v : ℝ) (hv : v ∈ I) :
      derivWithin (fun t => r (a,t)) I v = partialV D r (a,v) :=
    (B0.hasDerivWithinAt_vslice (hr.differentiableOn (by norm_num) _ (hcone v hv))
      hcone).derivWithin (hI v hv)
  have dp (v : ℝ) (hv : v ∈ I) :
      derivWithin (fun t => φ (a,t)) I v = partialV D φ (a,v) :=
    (B0.hasDerivWithinAt_vslice (hs.2.2.2.2.1.differentiableOn (by norm_num) _ (hcone v hv))
      hcone).derivWithin (hI v hv)
  have dd (v : ℝ) (hv : v ∈ I) :
      iteratedDerivWithin 2 (fun t => r (a,t)) I v = partialV D (partialV D r) (a,v) := by
    have he : EqOn (derivWithin (fun t => r (a,t)) I) (fun t => partialV D r (a,t)) I :=
      fun v hv => dr v hv
    rw [show (2:ℕ)=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
    rw [derivWithin_congr he (he hv)]
    exact (B0.hasDerivWithinAt_vslice
      (hrv.differentiableOn (by norm_num) _ (hcone v hv)) hcone).derivWithin (hI v hv)
  intro v hv
  let b := v/2
  have hab : a < b := by dsimp [b]; linarith only [hv.1,hv.2]
  have hb : b < 0 := by dsimp [b]; linarith only [hv.2]
  have sub : Icc a b ⊆ I := fun t ht => ⟨ht.1,ht.2.trans_lt hb⟩
  have hc : ∀ t ∈ Icc a b, (a,t) ∈ D := fun t ht => hcone t (sub ht)
  have hp : ∀ t ∈ Icc a b, 0 < partialV D r (a,t) := fun t ht => hpos t (sub ht)
  have dLog (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt
      (fun s => Real.log (O s/partialV D r (a,s)))
      ((1-ε)^2*(r (a,t)*(partialV D φ (a,t))^2/partialV D r (a,t))) (Icc a b) t := by
    have h1 := (hODE t (sub ht)).mono sub
    have h2 := (GammaCe.trace_hasDerivWithinAt hc
      (hrv.differentiableOn (by norm_num) _ (hc t ht))).log (hp t ht).ne'
    have heq : EqOn (fun s => Real.log (O s/partialV D r (a,s)))
        (fun s => Real.log (O s)-Real.log (partialV D r (a,s))) (Icc a b) := by
      intro s hs'
      exact Real.log_div (hO s (sub hs')).ne' (hp s hs').ne'
    have hd := (h1.sub h2).congr_of_mem (fun s hs' => heq hs') ht
    apply hd.congr_deriv
    simp only [Eps290.interiorLapseCoefficient]
    rw [dr t (sub ht),dp t (sub ht)]
    have hdd := dd t (sub ht)
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] at hdd
    rw [hdd]
    ring
  have dRight (t : ℝ) (ht : t ∈ Icc a b) :=
    ((GammaCe.solution_logGamma_derivative hs hc hp ht).const_mul ((1-ε)^2)).add_const
      (ε*(2-ε)*Real.log 2)
  have init : Real.log (O a/partialV D r (a,a)) =
      (1-ε)^2*Real.log (Ω (a,a)/partialV D r (a,a))+ε*(2-ε)*Real.log 2 := by
    rw [hO0,hΩ0,hr0]
    norm_num
    ring
  have eq := eq_of_has_deriv_right_eq
    (fun t ht => (dLog t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => (dRight t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => (dLog t ht).continuousWithinAt)
    (fun t ht => (dRight t ht).continuousWithinAt) init
  exact eq v ⟨hv.1,by dsimp [b]; linarith only [hv.2]⟩

end CriticalCollapse.BnChainA
