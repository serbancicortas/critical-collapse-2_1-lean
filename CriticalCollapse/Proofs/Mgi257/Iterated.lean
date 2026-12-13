module

public import CriticalCollapse.Proofs.Mgi257.Domain

@[expose] public section
namespace CriticalCollapse.Mgi257
open Set Filter Topology Mgd230 Mgv242 MeasureTheory
open scoped ENNReal

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hd hΛ hDp hv hu

/-- Graph node MG-VOL#iterated (MASS-GAP L335; WCC2 L1028–1033): the
iterated volume identity for a nonnegative integrand measurable only on the
truncation. `domRestrict` uses the induced measurable space on that domain;
no condition on the values of `E` outside it is required. -/
theorem dVol_lintegralOn {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))) {u₁ : ℝ}
    (h01 : u₀ ≤ u₁) (h1a : u₁ < a) (h1v : u₁ ≤ sliceInverse r u₀ a r₁)
    {E : ℝ × ℝ → ℝ≥0∞}
    (hE : Measurable ((truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁)).domRestrict E)) :
    ∫⁻ x in Ioc (0 : ℝ) r₁, ∫⁻ s in Ioc (Mg155.uB D r u₀)
        (min (generatorEndTime D r u₀ a x) (Mg155.uB D r u₁)),
        E (s, generatorRadius hd hDp hv hu s x) *
          ENNReal.ofReal (volumeForm hd hDp hv hu s x) =
      ∫⁻ s in Ioc (Mg155.uB D r u₀) (Mg155.uB D r u₁),
        ∫⁻ y in Ioc (0 : ℝ) (generatorRadius hd hDp hv hu s r₁), E (s, y) := by
  classical
  let T := truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁)
  let G := T.indicator E
  have hV := sliceInverse_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
  have hT : MeasurableSet T :=
    (truncatedDomain_isCompact hd hΛ hDp hu.1 h1a hV.1.2).measurableSet
  have hG : Measurable G := by
    apply measurable_of_restrict_of_restrict_compl hT
    · have heq : T.domRestrict G = T.domRestrict E := by
        funext q
        exact indicator_of_mem q.property E
      rw [heq]
      exact hE
    · have heq : Tᶜ.domRestrict G = fun _ => (0 : ℝ≥0∞) := by
        funext q
        exact indicator_of_notMem q.property E
      rw [heq]
      exact measurable_const
  have hleft : (∫⁻ x in Ioc (0 : ℝ) r₁, ∫⁻ s in Ioc (Mg155.uB D r u₀)
        (min (generatorEndTime D r u₀ a x) (Mg155.uB D r u₁)),
        E (s, generatorRadius hd hDp hv hu s x) *
          ENNReal.ofReal (volumeForm hd hDp hv hu s x)) =
      ∫⁻ x in Ioc (0 : ℝ) r₁, ∫⁻ s in Ioc (Mg155.uB D r u₀)
        (min (generatorEndTime D r u₀ a x) (Mg155.uB D r u₁)),
        G (s, generatorRadius hd hDp hv hu s x) *
          ENNReal.ofReal (volumeForm hd hDp hv hu s x) := by
    refine setLIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    have hm := generatorPoint_mem_truncatedDomain hd hΛ hDp hv hu hr₁ h01 h1a
      (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hs)
    rw [show G (s, generatorRadius hd hDp hv hu s x) =
      E (s, generatorRadius hd hDp hv hu s x) from indicator_of_mem hm E]
  rw [hleft, Mgv242.dVol_lintegral hd hΛ hDp hv hu hr₁ h01 h1a h1v hG]
  refine setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
  refine setLIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
  exact indicator_of_mem (slicePoint_mem_truncatedDomain hd hΛ hDp hv hu hr₁ h01 h1a h1v
    (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self hy)) E

end
end CriticalCollapse.Mgi257
