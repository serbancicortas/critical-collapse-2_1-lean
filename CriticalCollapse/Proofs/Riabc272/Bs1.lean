module

public import CriticalCollapse.Proofs.Riabc272.SourceFunctionals
public import CriticalCollapse.Proofs.GarfProv.Solves

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set CentreExt DoubleNull GarfExact

/-- Graph node RIA-BC, BS1: every truncated
functional vanishes on the centre of a negative-time centre-data solution.
Both scalar-error derivatives vanish by the frozen centre-data clauses. -/
theorem riaBc_bs1 {D : Set (ℝ × ℝ)} {k : ℕ} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    {t : ℝ} (ht : (t,t) ∈ D) :
    ∀ i, bootstrapQ c D Ω r φ i (t,t) = 0 := by
  have hc := hdata.2 (t,t) ht rfl
  have hG := (GarfProv.explicit_center c).2 (t,t) (hD0 ht) rfl
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hk : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hφ := (hs.2.2.2.2.1.of_le hk).differentiableOn (by norm_num) (t,t) ht
  have hg := (hg2.mono hD0).differentiableOn (by norm_num) (t,t) ht
  have eU := Model2.partialU_subset hD0 hs.2.1 ht (hg2.differentiableOn (by norm_num) _ (hD0 ht))
  have eV := Model2.partialV_subset hD0 hs.2.1 ht (hg2.differentiableOn (by norm_num) _ (hD0 ht))
  have hfu : partialU D (fun q => φ q-phi c q) (t,t) = 0 := by
    rw [partialU_sub (hs.2.1 _ ht) hφ hg,eU,hc.2.2.1,hG.2.2.1,sub_self]
  have hfv : partialV D (fun q => φ q-phi c q) (t,t) = 0 := by
    rw [partialV_sub (hs.2.1 _ ht) hφ hg,eV,hc.2.2.2.1,hG.2.2.2.1,sub_self]
  have he : energyAverage D (fun q => φ q-phi c q) (t,t) = 0 := by
    rw [energyAverage,(riaBc_averages_centre _ t).1,(riaBc_averages_centre _ t).2,hfu,hfv]
    norm_num
  have hγ : gamma c (t,t) = 2 := by
    unfold gamma
    rw [hG.2.2.2.2.1]
    norm_num
  intro i
  fin_cases i
  · change energyAverage D (fun q => φ q-phi c q) (t,t)/_ = 0
    rw [he,zero_div]
  · change |Real.log (Ω (t,t)/max (partialV D r (t,t)) (1/8))-Real.log (gamma c (t,t))|/_ = 0
    rw [hc.1,hc.2.2.2.2.1,hγ]
    norm_num
  · change |partialV D r (t,t)-1/2|/_ = 0
    rw [hc.1,sub_self,abs_zero,zero_div]

end CriticalCollapse.Riabc272
