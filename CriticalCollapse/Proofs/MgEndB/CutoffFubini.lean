module

public import CriticalCollapse.Proofs.MgEndB.CutoffCoordinates

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall: direct Bondi area integration over a region
with moving radial slices agrees with the iterated interval integral. -/
theorem moving_slice_set_integral {F : ℝ×ℝ → ℝ} {b : ℝ → ℝ} {V : Set (ℝ×ℝ)}
    {T ε : ℝ} (hT : 0 ≤ T) (hb : ∀ s ∈ Icc 0 T, ε ≤ b s)
    (hV : MeasurableSet V) (hi : IntegrableOn F V)
    (he : V = {q | q.1 ∈ Icc 0 T ∧ q.2 ∈ Icc ε (b q.1)}) :
    (∫ q in V, F q) = ∫ s in (0:ℝ)..T, ∫ y in ε..b s, F (s,y) := by
  have hI : Integrable (V.indicator F) volume := (integrable_indicator_iff hV).mpr hi
  have hIp : Integrable (V.indicator F) ((volume:Measure ℝ).prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [← integral_indicator hV,Measure.volume_eq_prod,MeasureTheory.integral_prod _ hIp]
  have hind : ∀ s, (∫ y, V.indicator F (s,y)) =
      (Icc (0:ℝ) T).indicator (fun s => ∫ y in ε..b s, F (s,y)) s := by
    intro s
    by_cases hs : s ∈ Icc 0 T
    · rw [indicator_of_mem hs]
      have hpoint : ∀ y, V.indicator F (s,y) = (Icc ε (b s)).indicator (fun y => F (s,y)) y := by
        intro y
        simp only [he,indicator_apply,mem_setOf_eq,hs,true_and]
      simp_rw [hpoint]
      rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (hb s hs)]
    · rw [indicator_of_notMem hs]
      have hzero : ∀ y, V.indicator F (s,y) = 0 := by
        intro y
        exact indicator_of_notMem (by rw [he]; exact fun hh => hs hh.1) F
      simp only [hzero,integral_zero]
  simp_rw [hind]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hT]

/-- MG-PSIp#gronwall: actual cutoff set integrals are precisely their
Bondi-time / radial-slice iterates, for any continuous cutoff density. -/
theorem psi_cutoff_set_integral {k : ℕ} {Λ R a ρ₀ u ε : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hu : u ∈ Ico 0 a) (hε : ε ∈ Ioc 0 (r (u,a)))
    {F : ℝ×ℝ → ℝ} (hF : ContinuousOn F (cutoffBondi D r a u ε)) :
    (∫ q in cutoffBondi D r a u ε, F q) =
      ∫ s in (0:ℝ)..uB D r u, ∫ y in ε..r (Function.invFunOn (uB D r) (Icc 0 a) s,a), F (s,y) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hsu : 0 ≤ uB D r u := by
    have hh := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
      ⟨le_rfl,ha.le⟩ ⟨hu.1,hu.2.le⟩ hu.1
    simpa only [uB,intervalIntegral.integral_same] using hh
  have hc := psi_cutoff_coordinates hΛ hd hρ hm hDp hv ha2 hu hε
  have hK := cutoffBondi_isCompact hΛ hd hDp hv hu.1 hu.2 hε.1
  exact moving_slice_set_integral hsu (fun s hs => (hc.2.2.1 s hs).1) hK.isClosed.measurableSet
    (hF.integrableOn_compact hK) hc.2.2.2

end CriticalCollapse.MgEndB
