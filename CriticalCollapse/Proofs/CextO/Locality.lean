module

public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology

variable {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}

/-- Local calculus for graph node GT-CT-CEXT-O/route-stage1 (CT L751): null partials
agree for fields with the same germ on domains with the same germ. -/
theorem partialU_germ_eq (hDE : D =ᶠ[𝓝 p] E)
    (hfg : f =ᶠ[𝓝[D] p] g) (hp : f p = g p) :
    partialU D f p = partialU E g p := by
  unfold partialU
  rw [hfg.fderivWithin_eq hp, fderivWithin_congr_set hDE]

/-- Local calculus for graph node GT-CT-CEXT-O/route-stage1 (CT L751), v partial. -/
theorem partialV_germ_eq (hDE : D =ᶠ[𝓝 p] E)
    (hfg : f =ᶠ[𝓝[D] p] g) (hp : f p = g p) :
    partialV D f p = partialV E g p := by
  unfold partialV
  rw [hfg.fderivWithin_eq hp, fderivWithin_congr_set hDE]

/-- Local calculus for graph node GT-CT-CEXT-O/route-stage1 (CT L751): equality of
field germs also gives equality of the germs of u partials. -/
theorem partialU_germ_eventuallyEq (hDE : D =ᶠ[𝓝 p] E)
    (hfg : f =ᶠ[𝓝[D] p] g) :
    partialU D f =ᶠ[𝓝[D] p] partialU E g := by
  filter_upwards [(hfg.fderivWithin (𝕜 := ℝ)),
    (fderivWithin_eventually_congr_set (𝕜 := ℝ) (f := g) hDE).filter_mono
      nhdsWithin_le_nhds] with q hq hq'
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) (hq.trans hq')

/-- Local calculus for graph node GT-CT-CEXT-O/route-stage1 (CT L751), v partial germs. -/
theorem partialV_germ_eventuallyEq (hDE : D =ᶠ[𝓝 p] E)
    (hfg : f =ᶠ[𝓝[D] p] g) :
    partialV D f =ᶠ[𝓝[D] p] partialV E g := by
  filter_upwards [(hfg.fderivWithin (𝕜 := ℝ)),
    (fderivWithin_eventually_congr_set (𝕜 := ℝ) (f := g) hDE).filter_mono
      nhdsWithin_le_nhds] with q hq hq'
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (hq.trans hq')

/-- Graph node GT-CT-CEXT-O/route-stage1 (CT L751): the five equations transfer
across local gluing, including their second within-domain derivatives. -/
theorem doubleNullSystemAt_germ {Λ : ℝ} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hDE : D =ᶠ[𝓝 p] E)
    (hΩ : Ω =ᶠ[𝓝[D] p] Ω') (hr : r =ᶠ[𝓝[D] p] r')
    (hφ : φ =ᶠ[𝓝[D] p] φ')
    (eΩ : Ω p = Ω' p) (er : r p = r' p) (eφ : φ p = φ' p)
    (hsys : Model2.DoubleNullSystemAt Λ D Ω r φ p) :
    Model2.DoubleNullSystemAt Λ E Ω' r' φ' p := by
  have eU := partialU_germ_eq hDE hφ eφ
  have eV := partialV_germ_eq hDE hφ eφ
  have erU := partialU_germ_eq hDE hr er
  have erV := partialV_germ_eq hDE hr er
  have eφUV := partialU_germ_eq hDE (partialV_germ_eventuallyEq hDE hφ) eV
  have erUV := partialU_germ_eq hDE (partialV_germ_eventuallyEq hDE hr) erV
  have hlog : (fun q => Real.log (Ω q)) =ᶠ[𝓝[D] p] (fun q => Real.log (Ω' q)) :=
    hΩ.fun_comp Real.log
  have elog := congrArg Real.log eΩ
  have elogV := partialV_germ_eq hDE hlog elog
  have elogUV := partialU_germ_eq hDE (partialV_germ_eventuallyEq hDE hlog) elogV
  have hfluxU : (fun q => (Ω q)⁻¹ * partialU D r q) =ᶠ[𝓝[D] p]
      (fun q => (Ω' q)⁻¹ * partialU E r' q) :=
    hΩ.inv.mul (partialU_germ_eventuallyEq hDE hr)
  have hfluxV : (fun q => (Ω q)⁻¹ * partialV D r q) =ᶠ[𝓝[D] p]
      (fun q => (Ω' q)⁻¹ * partialV E r' q) :=
    hΩ.inv.mul (partialV_germ_eventuallyEq hDE hr)
  have efluxU := partialU_germ_eq hDE hfluxU (by rw [eΩ, erU])
  have efluxV := partialV_germ_eq hDE hfluxV (by rw [eΩ, erV])
  unfold Model2.DoubleNullSystemAt at hsys ⊢
  simpa only [eΩ, er, eU, eV, erU, erV, eφUV, erUV, elogUV, efluxU, efluxV] using hsys

/-- Graph node GT-CT-CEXT-O/route-stage1 (CT L751): the regular-centre mass also
transfers across local gluing with within-domain derivatives. -/
theorem hawkingMass_germ_eq {Λ : ℝ} {Ω r Ω' r' : ℝ × ℝ → ℝ}
    (hDE : D =ᶠ[𝓝 p] E) (hΩ : Ω p = Ω' p)
    (hr : r =ᶠ[𝓝[D] p] r') (er : r p = r' p) :
    hawkingMass Λ D Ω r p = hawkingMass Λ E Ω' r' p := by
  unfold hawkingMass
  rw [hΩ, er, partialU_germ_eq hDE hr er, partialV_germ_eq hDE hr er]

/-- Graph node GT-CT-CEXT-O/route-stage1 (CT L751): a relatively open local
subdomain has the same domain germ as its ambient domain. -/
theorem set_germ_of_mem_nhdsWithin (hDE : D ⊆ E) (hD : D ∈ 𝓝[E] p) :
    D =ᶠ[𝓝 p] E := by
  have h := (mem_nhdsWithin_iff_eventuallyEqSet.mp hD).symm
  simpa only [inter_eq_right.mpr hDE] using h

end CriticalCollapse.CextO
