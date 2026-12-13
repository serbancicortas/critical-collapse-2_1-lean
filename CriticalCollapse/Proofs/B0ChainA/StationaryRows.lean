module

public import CriticalCollapse.Proofs.B0ChainA.TraceRows

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 Elem

/-- Graph node B0-HYP51: the restriction of
any continuous REG41 field to a fixed incoming ray tends to its selected cone
value, including on the initial ray. -/
theorem hyp51_slice_tendsto {n : ℕ} (hn : 1 ≤ n) {Λ uIn u : ℝ}
    (hΛ : Λ < 0) (hu : u ∈ Ico uIn 0) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn)) :
    Tendsto (fun V => f (u,V)) (𝓝[<] 0) (𝓝 (f (u,0))) := by
  have hVC : b0VC n Λ u < 0 := b0Vchart_neg (b0vC_neg n hΛ hu.2)
  have hmap : MapsTo (fun V => (u,V)) (Icc (b0VC n Λ u) 0)
      (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) := by
    intro V hV
    rcases lt_or_eq_of_le hV.2 with hV0 | rfl
    · exact Or.inl ((reg41_region_iff hn hΛ).2 ⟨hu.1,hu.2,hV.1,hV0⟩)
    · exact Or.inr ⟨hu.1,hu.2,rfl⟩
  have hc := (hf.comp (continuousOn_const.prodMk continuousOn_id) hmap) 0 ⟨hVC.le,le_rfl⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [(eventually_gt_nhds hVC).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with V hV hV0
  exact ⟨hV.le,hV0.le⟩

/-- Graph node B0-HYP51: two-sided bounds
with only u dependence pass to the cone with their original constants. -/
theorem hyp51_twoSided_trace {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {f : ℝ × ℝ → ℝ} {L U : ℝ → ℝ}
    (hf : ContinuousOn f (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (hbound : ∀ p ∈ toUV n '' regionII n Λ uIn, L p.1 ≤ f p ∧ f p ≤ U p.1) :
    ∀ u ∈ Ico uIn 0, L u ≤ f (u,0) ∧ f (u,0) ≤ U u := by
  intro u hu
  have ht := hyp51_slice_tendsto hn hΛ hu hf
  have hVC : b0VC n Λ u < 0 := b0Vchart_neg (b0vC_neg n hΛ hu.2)
  have hh : ∀ᶠ V in 𝓝[<] 0, L u ≤ f (u,V) ∧ f (u,V) ≤ U u := by
    filter_upwards [(eventually_gt_nhds hVC).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with V hV hV0
    exact hbound (u,V) ((reg41_region_iff hn hΛ).2 ⟨hu.1,hu.2,hV.le,hV0⟩)
  exact ⟨ge_of_tendsto ht (hh.mono fun _ h => h.1),
    le_of_tendsto ht (hh.mono fun _ h => h.2)⟩

/-- Graph node B0-HYP51:
all stationary IN41-c rows pass to the cone, with no loss of coefficient.
The hypotheses are explicit source-data rows; this helper is not a named
conditional export from a fragment of IN41. -/
theorem hyp51_stationary_rows {n : ℕ} (hn : 4 ≤ n) {Λ uIn C : ℝ} (hΛ : Λ < 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ
      (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) Ω r φ)
    (hbounds :
      let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      ∀ p ∈ toUV n '' regionII n Λ uIn,
        C⁻¹*|p.1| ≤ r p ∧ r p ≤ C*|p.1| ∧
        C⁻¹*|p.1|^(b0c n^2) ≤ Ω p ∧ Ω p ≤ C*|p.1|^(b0c n^2) ∧
        |partialU D φ p - b0c n/(|p.1|)| ≤ C*|p.1|^(1-b0alpha n) ∧
        |partialU D (fun p => Real.log (Ω p)) p| ≤ C*|p.1|^(-1 : ℝ) ∧
        |r p - -p.1/2| ≤ C*|p.1|^(b0c n^2+2) ∧
        |partialU D r p+1/2| ≤ C*|p.1|^2 ∧
        |partialU D (partialU D r) p| ≤ C*|p.1|) :
    let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
    ∀ u ∈ Ico uIn 0,
      C⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C*|u| ∧
      C⁻¹*|u|^(b0c n^2) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C*|u|^(b0c n^2) ∧
      |partialU D φ (u,0) - b0c n/(|u|)| ≤ C*|u|^(1-b0alpha n) ∧
      |partialU D (fun p => Real.log (Ω p)) (u,0)| ≤ C*|u|^(-1 : ℝ) ∧
      |r (u,0) - -u/2| ≤ C*|u|^(b0c n^2+2) ∧
      |partialU D r (u,0)+1/2| ≤ C*|u|^2 ∧
      |partialU D (partialU D r) (u,0)| ≤ C*|u| := by
  dsimp only at hbounds ⊢
  let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
  have hd := hsol.2.1
  have hφ : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hl : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D :=
    (hsol.2.2.1.of_le (by norm_num)).log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have cuφ := (Calc.contDiffOn_partialU hd hφ).continuousOn
  have cur := (Calc.contDiffOn_partialU hd hr).continuousOn
  have cul := (Calc.contDiffOn_partialU hd hl).continuousOn
  have cuur := (Calc.contDiffOn_partialU hd (Calc.contDiffOn_partialU hd hr)).continuousOn
  have hhR := hyp51_twoSided_trace (by omega) hΛ hr.continuousOn (L := fun u => C⁻¹*|u|) (U := fun u => C*|u|)
    (fun p hp => ⟨(hbounds p hp).1,(hbounds p hp).2.1⟩)
  have hhΩ := hyp51_twoSided_trace (by omega) hΛ hsol.2.2.1.continuousOn (L := fun u => C⁻¹*|u|^(b0c n^2)) (U := fun u => C*|u|^(b0c n^2))
    (fun p hp => ⟨(hbounds p hp).2.2.1,(hbounds p hp).2.2.2.1⟩)
  intro u hu
  have ht (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f D) :
      Tendsto (fun V => f (u,V)) (𝓝[<] 0) (𝓝 (f (u,0))) :=
    hyp51_slice_tendsto (by omega) hΛ hu hf
  have hb' {f : ℝ × ℝ → ℝ} {B : ℝ} (hf : ContinuousOn f D)
      (h : ∀ V ∈ Ioo (b0VC n Λ u) 0, |f (u,V)| ≤ C*B) : |f (u,0)| ≤ C*B := by
    apply hyp51_bound_at_cone (by omega) hΛ hu hf (e := fun _ => 0) tendsto_const_nhds
    intro V hV
    simpa using h V hV
  have raw (V : ℝ) (hV : V ∈ Ioo (b0VC n Λ u) 0) :=
    hbounds (u,V) ((reg41_region_iff (by omega) hΛ).2 ⟨hu.1,hu.2,hV.1.le,hV.2⟩)
  have hdu := (ht (partialU D φ) cuφ).sub_const (b0c n / |u|)
  have hRerr := (ht r hr.continuousOn).sub_const (-u/2)
  have hruerr := (ht (partialU D r) cur).add_const (1/2)
  have eventuallyRows : ∀ᶠ V in 𝓝[<] 0, V ∈ Ioo (b0VC n Λ u) 0 := by
    filter_upwards [(eventually_gt_nhds (b0Vchart_neg (b0vC_neg n hΛ hu.2))).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with V hV hV0
    exact ⟨hV,hV0⟩
  exact ⟨(hhR u hu).1,(hhR u hu).2,(hhΩ u hu).1,(hhΩ u hu).2,
    le_of_tendsto hdu.abs (eventuallyRows.mono fun V hV => (raw V hV).2.2.2.2.1),
    hb' cul (fun V hV => (raw V hV).2.2.2.2.2.1),
    le_of_tendsto hRerr.abs (eventuallyRows.mono fun V hV => (raw V hV).2.2.2.2.2.2.1),
    le_of_tendsto hruerr.abs (eventuallyRows.mono fun V hV => (raw V hV).2.2.2.2.2.2.2.1),
    hb' cuur (fun V hV => (raw V hV).2.2.2.2.2.2.2.2)⟩

end CriticalCollapse.B0ChainA
