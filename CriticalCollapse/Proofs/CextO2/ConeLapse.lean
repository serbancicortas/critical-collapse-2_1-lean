module

public import CriticalCollapse.Proofs.CextO2.ConeData
public import CriticalCollapse.Proofs.CextO2.LocalGauge

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt BdBondi ZClass
open scoped ENNReal

/-- Graph node CTX-STRIP, initial log-lapse supremum
(GT-06): differentiating omega'=v(phi')^2
on the actual cone gives the uniform second-edge supremum bound
K^2+aKM/2. Only source (K), Y data and within-interval derivatives are used. -/
theorem ctxStrip_coneLogLapseSup {Λ R a α K M v₀ v₁ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hv₀ : 0 < v₀) (hv : v₀ < v₁) (hvR : v₁ ≤ 2*R) (hva : v₁ ≤ a) :
    supNorm1 (Icc v₀ v₁)
      (iteratedDerivWithin 2 (fun v => Real.log (Ω (0,v))) (Icc v₀ v₁)) ≤
        ENNReal.ofReal (K^2+a*K*M/2) := by
  let I := Icc v₀ v₁
  let f := fun v => φ (0,v)
  let w := fun v => Real.log (Ω (0,v))
  have hI := uniqueDiffOn_Icc hv
  have hs := hdev.2.2.2.2.2.1
  have hcone : ∀ v ∈ I, (0,v) ∈ D := fun v hv' =>
    hdev.2.2.2.2.1 ⟨rfl,hv₀.le.trans hv'.1,hv'.2.trans hvR⟩
  have hlow : ∀ v ∈ I, (0,v) ∈ lowerRegion a D := fun v hv' =>
    ⟨le_rfl,hv₀.le.trans hv'.1,hv'.2.trans hva,hcone v hv'⟩
  have hK : 0 < K := (hs.2.2.2.2.2.1 (0,v₀) (hcone _ ⟨le_rfl,hv.le⟩)).trans_le
    (hb.lapseUpper _ (hlow _ ⟨le_rfl,hv.le⟩))
  have ha : 0 ≤ a := by linarith
  have hω := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hf : ContDiffOn ℝ 2 f I := hs.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hcone
  have hfd : ContDiffOn ℝ 1 (derivWithin f I) I := hf.derivWithin hI (by norm_num)
  have hline (t : ℝ) : HasDerivWithinAt (fun v : ℝ => ((0,v) : ℝ × ℝ)) (0,1) I t := by
    simpa using ((hasDerivAt_const t 0).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hdf : ∀ t ∈ I, HasDerivWithinAt f (partialV D φ (0,t)) I t :=
    fun t ht => (hs.2.2.2.2.1.differentiableOn (by norm_num) _ (hcone t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hline t) hcone
  have hdw : ∀ t ∈ I, HasDerivWithinAt w (partialV D (fun p => Real.log (Ω p)) (0,t)) I t :=
    fun t ht => (hω.differentiableOn (by norm_num) _ (hcone t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hline t) hcone
  have ew : ∀ t ∈ I, derivWithin w I t = t*(derivWithin f I t)^2 := by
    intro t ht
    rw [(hdw t ht).derivWithin (hI t ht),ctxPersP1_coneLogLapse hdev
      ⟨hv₀.le.trans ht.1,ht.2.trans hvR⟩,← (hdf t ht).derivWithin (hI t ht)]
  have hphi1 : ∀ t ∈ I, |derivWithin f I t| ≤ K := by
    intro t ht
    rw [(hdf t ht).derivWithin (hI t ht)]
    have hh := hb.scalar _ (hlow t ht)
    linarith [abs_nonneg (partialU D φ (0,t))]
  have hphi2 : ∀ t ∈ I, |iteratedDerivWithin 2 f I t| ≤ M/4 := by
    have hh := (ctxStrip_coneScalarEdge hdev hd hNorm hα0 hα1 hM hv₀ le_rfl hv hvR).1
    intro t ht
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M/4)).mp
    exact (le_iSup₂_of_le t ht le_rfl).trans hh
  apply iSup₂_le
  intro t ht
  have h2 : HasDerivWithinAt (derivWithin f I) (iteratedDerivWithin 2 f I t) I t := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      (hfd.differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have hp := (hasDerivWithinAt_id t I).mul (h2.pow 2)
  have hdd : iteratedDerivWithin 2 w I t =
      (derivWithin f I t)^2+2*t*derivWithin f I t*iteratedDerivWithin 2 f I t := by
    have he := (hp.congr (fun s hs => ew s hs) (ew t ht)).derivWithin (hI t ht)
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    convert he using 1
    simp only [Pi.pow_apply,id_eq,iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    ring
  apply ENNReal.ofReal_le_ofReal
  rw [hdd]
  apply (abs_add_le _ _).trans
  rw [abs_pow,abs_mul,abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num,
    abs_of_nonneg (hv₀.le.trans ht.1)]
  calc |derivWithin f I t|^2+2*t*|derivWithin f I t| *|iteratedDerivWithin 2 f I t|
      ≤ K^2+2*a*K*(M/4) := by
        gcongr <;> first | exact hphi1 t ht | exact ht.2.trans hva | exact hphi2 t ht
    _ = K^2+a*K*M/2 := by ring

end CriticalCollapse.CextO2
