module

public import CriticalCollapse.Proofs.Mgd230.Generators
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section
namespace CriticalCollapse.Mgd230
open Set Filter Topology

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
include hd hΛ hDp

/-- Graph node MG-DOMAIN (MASS-GAP L304; WCC2 L936–939): the inverse
normalized time has reciprocal centre lapse as its within-domain derivative.
The assertion holds for every real function representing the indexed inverse
on its domain; no extension is defined as an exported carrier. -/
lemma timeInverse_hasDeriv {t : ℝ} (ht : t ∈ Ico 0 a)
    (f : ℝ → ℝ)
    (hf : ∀ s (hs : s ∈ Mg155.uB D r '' Icc 0 a), f s = timeInverse D r a s hs) :
    HasDerivWithinAt f (2 * partialV D r (t,t))⁻¹
      (Mg155.uB D r '' Ico 0 a) (Mg155.uB D r t) := by
  have ha : 0 ≤ a := ht.1.trans ht.2.le
  have hm := uB_strictMono hd hDp hΛ ha
  have he : f (Mg155.uB D r t) = t := by
    rw [hf _ ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩,timeInverse_uB hd hΛ hDp ha ⟨ht.1,ht.2.le⟩]
  have hfi : EqOn f (Function.invFunOn (Mg155.uB D r) (Icc 0 a))
      (Mg155.uB D r '' Icc 0 a) := by
    rintro s ⟨x,hx,rfl⟩
    rw [hf _ ⟨x,hx,rfl⟩,timeInverse_uB hd hΛ hDp ha hx,
      hm.injOn.leftInvOn_invFunOn hx]
  have hc : ContinuousOn f (Mg155.uB D r '' Icc 0 a) :=
    (Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc
      (uB_continuous hd hDp hΛ ha) hm.injOn).congr hfi
  have hct := (hc _ ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩).mono (image_mono Ico_subset_Icc_self)
  have hmap : MapsTo f (Mg155.uB D r '' Ico 0 a) (Ico 0 a) := by
    rintro s ⟨x,hx,rfl⟩
    rw [hf _ ⟨x,⟨hx.1,hx.2.le⟩,rfl⟩,
      timeInverse_uB hd hΛ hDp ha ⟨hx.1,hx.2.le⟩]
    exact hx
  have hfg : (Mg155.uB D r) ∘ f =ᶠ[𝓝[Mg155.uB D r '' Ico 0 a] (Mg155.uB D r t)] id := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨x,hx,rfl⟩ := hs
    simp only [Function.comp_apply,id_eq]
    rw [hf _ ⟨x,⟨hx.1,hx.2.le⟩,rfl⟩,
      timeInverse_uB hd hΛ hDp ha ⟨hx.1,hx.2.le⟩]
  have hder := Mg155.uB_hasDerivWithinAt (Mg155.uB_integrand_continuousOn hd hDp) ht
  have hp := (BpMon4.gt08_diagonalLowerBound hd hΛ
    (hDp (Mg155.diag_mem_deltaP ht)) (hDp (Mg155.diag_mem_deltaP ht))).2
  have hn : 2 * partialV D r (t,t) ≠ 0 := by positivity
  have hder' : HasFDerivWithinAt (Mg155.uB D r)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (2 * partialV D r (t,t))) (Ico 0 a)
      (f (Mg155.uB D r t)) := by
    rw [he]
    exact hder.hasFDerivWithinAt
  have hInv := hder'.of_comp_of_leftInverse
    (hct.tendsto_nhdsWithin hmap) (hasFDerivWithinAt_id _ _) hfg
    (f'symm := (2 * partialV D r (t,t))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (by
      intro x
      change (2 * partialV D r (t,t))⁻¹ * (x * (2 * partialV D r (t,t))) = x
      rw [mul_left_comm,inv_mul_cancel₀ hn,mul_one]) (show Mg155.uB D r t ∈ Mg155.uB D r '' Ico 0 a from ⟨t,ht,rfl⟩)
  simpa using hInv.hasDerivWithinAt

/-- Graph node MG-DOMAIN (MASS-GAP L304; WCC2 L936–939): a constant-v
line in the Bondi chart has tangent n = (1,-γ̄/2), with derivatives within its
actual parameter interval, including a regular centre endpoint. -/
theorem constantV_tangent {u₀ v t : ℝ} (hu₀ : 0 ≤ u₀) (hv : v ≤ a)
    (ht : t ∈ Icc u₀ v ∩ Iio a) (f : ℝ → ℝ × ℝ)
    (hf : ∀ s (hs : s ∈ Mg155.uB D r '' (Icc u₀ v ∩ Iio a)),
      f s = (s,r (timeInverse D r a s (image_mono
        (fun x hx => (show x ∈ Icc 0 a from ⟨hu₀.trans hx.1.1,hx.2.le⟩)) hs),v))) :
    HasDerivWithinAt f
      (1,-Mg155.bondiGammabarB D r (t,v) / 2)
      (Mg155.uB D r '' (Icc u₀ v ∩ Iio a)) (Mg155.uB D r t) := by
  have htI : t ∈ Ico 0 a := ⟨hu₀.trans ht.1.1,ht.2⟩
  have ha : 0 ≤ a := htI.1.trans htI.2.le
  let g := Function.invFunOn (Mg155.uB D r) (Icc 0 a)
  have hm := uB_strictMono hd hDp hΛ ha
  have hg : ∀ s (hs : s ∈ Mg155.uB D r '' Icc 0 a),
      g s = timeInverse D r a s hs := by
    rintro s ⟨x,hx,rfl⟩
    rw [timeInverse_uB hd hΛ hDp ha hx]
    exact hm.injOn.leftInvOn_invFunOn hx
  have he : g (Mg155.uB D r t) = t := hm.injOn.leftInvOn_invFunOn ⟨htI.1,htI.2.le⟩
  have hsub : Mg155.uB D r '' (Icc u₀ v ∩ Iio a) ⊆ Mg155.uB D r '' Ico 0 a :=
    image_mono (fun x hx => ⟨hu₀.trans hx.1.1,hx.2⟩)
  have hInv := (timeInverse_hasDeriv hd hΛ hDp htI g hg).mono hsub
  have hl := hInv.prodMk (hasDerivWithinAt_const (Mg155.uB D r t)
    (Mg155.uB D r '' (Icc u₀ v ∩ Iio a)) v)
  have hmap : MapsTo (fun s => (g s,v))
      (Mg155.uB D r '' (Icc u₀ v ∩ Iio a)) D := by
    rintro s ⟨x,hx,rfl⟩
    change (g (Mg155.uB D r x),v) ∈ D
    have hgx : g (Mg155.uB D r x) = x :=
      hm.injOn.leftInvOn_invFunOn ⟨hu₀.trans hx.1.1,hx.2.le⟩
    rw [hgx]
    exact slice_mem hDp ⟨hu₀.trans hx.1.1,hx.2⟩ ⟨hx.1.2,hv⟩
  have sol := hd.2.2.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D := sol.2.2.2.1.of_le (by
    have hk := sol.1; norm_cast; omega)
  have hfr : HasFDerivWithinAt r
      (fderivWithin ℝ r D (g (Mg155.uB D r t),v)) D
      (g (Mg155.uB D r t),v) :=
    (hr1.differentiableOn (by norm_num) _ (hmap ⟨t,ht,rfl⟩)).hasFDerivWithinAt
  have hrad := hfr.comp_hasDerivWithinAt (Mg155.uB D r t) hl hmap
  have hdEq : (fderivWithin ℝ r D (g (Mg155.uB D r t),v))
      ((2 * partialV D r (t,t))⁻¹,0) = -Mg155.bondiGammabarB D r (t,v) / 2 := by
    rw [he,Calc.fderivWithin_eq_partials]
    simp [Mg155.bondiGammabarB,div_eq_mul_inv]
    ring
  rw [hdEq] at hrad
  apply ((hasDerivWithinAt_id _ _).prodMk hrad).congr_of_mem
    (x := Mg155.uB D r t) (s := Mg155.uB D r '' (Icc u₀ v ∩ Iio a))
  · intro s hs
    exact (hf s hs).trans (Prod.ext rfl (congrArg (fun z => r (z,v))
      (hg s (image_mono
        (fun x hx => (show x ∈ Icc 0 a from ⟨hu₀.trans hx.1.1,hx.2.le⟩)) hs)).symm))
  · exact ⟨t,ht,rfl⟩

/-- Graph node MG-DOMAIN (MASS-GAP L304; WCC2 L936–939): every
representative of the indexed χ on its actual parameter domain has the incoming
null tangent. Derivatives are taken within that domain. -/
theorem chi_tangent
    (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
    {u₀ r₀ t : ℝ} (hu : u₀ ∈ Ico 0 a) (hr : r₀ ∈ Icc 0 (r (u₀,a)))
    (ht : t ∈ Icc u₀ (generatorV hd hDp hv hu r₀ hr) ∩ Iio a)
    (f : ℝ → ℝ × ℝ)
    (hf : ∀ s (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr),
      f s = chi hd hDp hv hu r₀ hr s hs) :
    HasDerivWithinAt f
      (1,-Mg155.bondiGammabarB D r (t,generatorV hd hDp hv hu r₀ hr) / 2)
      (generatorTimes hd hDp hv hu r₀ hr) (Mg155.uB D r t) := by
  exact constantV_tangent hd hΛ hDp hu.1
    (generatorV_spec hd hDp hv hu hr).1.2 ht f hf

end
end CriticalCollapse.Mgd230
