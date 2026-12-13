module

public import CriticalCollapse.Proofs.Mgi284.WeightedTruncation

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP` (monotone convergence):
a nonnegative density with uniformly bounded integrals on an increasing
measurable exhaustion is integrable on the union, with the same bound. -/
theorem mgH1Imp_integrable_exhaustion {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {K : ℕ → Set α} {F : α → ℝ} {C : ℝ}
    (hKm : ∀ n, MeasurableSet (K n)) (hmono : Monotone K)
    (hi : ∀ n, IntegrableOn F (K n) μ)
    (hnn : ∀ q ∈ ⋃ n, K n, 0 ≤ F q)
    (hbound : ∀ n, (∫ q in K n, F q ∂μ) ≤ C) :
    IntegrableOn F (⋃ n, K n) μ ∧ (∫ q in ⋃ n, K n, F q ∂μ) ≤ C := by
  have hm : MeasurableSet (⋃ n, K n) := MeasurableSet.iUnion hKm
  have haemeas : AEStronglyMeasurable F (μ.restrict (⋃ n, K n)) :=
    AEStronglyMeasurable.iUnion (fun n => (hi n).aestronglyMeasurable)
  have hn : ∀ᵐ q ∂μ.restrict (⋃ n, K n), 0 ≤ F q :=
    ae_restrict_of_forall_mem hm hnn
  have hln : ∀ n, (∫⁻ q in K n, ENNReal.ofReal (F q) ∂μ) = ENNReal.ofReal (∫ q in K n, F q ∂μ) := by
    intro n
    exact (ofReal_integral_eq_lintegral_ofReal (hi n)
      (ae_restrict_of_forall_mem (hKm n) (fun q hq => hnn q (mem_iUnion.mpr ⟨n,hq⟩)))).symm
  have hl : (∫⁻ q in ⋃ n, K n, ENNReal.ofReal (F q) ∂μ) ≤ ENNReal.ofReal C := by
    rw [setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact iSup_le (fun n => by rw [hln n]; exact ENNReal.ofReal_le_ofReal (hbound n))
  have hf : HasFiniteIntegral F (μ.restrict (⋃ n, K n)) := by
    change (∫⁻ q in ⋃ n, K n, ‖F q‖ₑ ∂μ) < ⊤
    have he : (∫⁻ q in ⋃ n, K n, ‖F q‖ₑ ∂μ) = ∫⁻ q in ⋃ n, K n, ENNReal.ofReal (F q) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hn] with q hq
      rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hq]
    rw [he]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  have hFi : IntegrableOn F (⋃ n, K n) μ := ⟨haemeas,hf⟩
  refine ⟨hFi,?_⟩
  have hCn : 0 ≤ C := (setIntegral_nonneg (hKm 0)
    (fun q hq => hnn q (mem_iUnion.mpr ⟨0,hq⟩))).trans (hbound 0)
  rw [← ENNReal.ofReal_le_ofReal_iff hCn,ofReal_integral_eq_lintegral_ofReal hFi hn]
  exact hl

/-- Graph node `MG-H1-IMP`: uniform bounds on
all finite weighted bulks give integrability and the same bound on the whole
source cone, without assuming finiteness of that whole-cone integral. -/
theorem mgH1Imp_bulk_of_truncations {k : ℕ} {Λ R ρ C : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hρ : ρ < 1)
    {F G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (bondiImage D r a))
    (hFG : ∀ q ∈ bondiImage D r a, F q = q.2 ^ (-ρ) * G q)
    (hnn : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ F q)
    (hbound : ∀ u₁ ∈ Ico u₀ a,
      (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)), F (s,y)) ≤ C) :
    IntegrableOn F (bondiDomain D r u₀ a) volume ∧ (∫ q in bondiDomain D r u₀ a, F q) ≤ C := by
  let uSeq : ℕ → ℝ := fun n => a - (a - u₀) / (n + 1 : ℝ)
  have huSeq : ∀ n : ℕ, uSeq n ∈ Ico u₀ a := by
    intro n
    have hn : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
    have hau : 0 < a - u₀ := sub_pos.mpr hu.2
    have hdiv : (a - u₀) / (n + 1 : ℝ) ≤ a - u₀ := div_le_self hau.le hn
    have hpos : 0 < (a - u₀) / (n + 1 : ℝ) := div_pos hau (by positivity)
    exact ⟨by dsimp only [uSeq]; linarith,by dsimp only [uSeq]; linarith⟩
  have hSeqmono : Monotone uSeq := by
    intro m n hmn
    dsimp only [uSeq]
    have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hh := div_le_div_of_nonneg_left (sub_nonneg.mpr hu.2.le) (by positivity : (0 : ℝ) < m + 1) hmn'
    linarith
  have hunion : (⋃ n : ℕ, truncatedDomain D r u₀ (uSeq n) a) = bondiDomain D r u₀ a := by
    ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n,p,hp,rfl⟩
      exact ⟨p,⟨hp.1,hp.2.2.1,hp.2.2.2,hp.2.1.trans_lt (huSeq n).2⟩,rfl⟩
    · rintro ⟨⟨t,v⟩,⟨ht0,htv,hva,hta⟩,rfl⟩
      have hpos : 0 < a - t := sub_pos.mpr hta
      obtain ⟨n,hn⟩ := exists_nat_gt ((a - u₀) / (a - t))
      have hle : (a - u₀) / (n + 1 : ℝ) ≤ a - t := by
        rw [div_le_iff₀ (by positivity)]
        have hn1 : (a - u₀) / (a - t) < n + 1 := hn.trans (by linarith)
        have hh := (div_lt_iff₀ hpos).mp hn1
        nlinarith only [hh]
      exact ⟨n,(t,v),⟨ht0,by dsimp only [uSeq]; linarith,htv,hva⟩,rfl⟩
  have hKm : ∀ n, MeasurableSet (truncatedDomain D r u₀ (uSeq n) a) := fun n =>
    (Mgi257.truncatedDomain_isCompact hd hΛ hDp hu.1 (huSeq n).2 le_rfl).measurableSet
  have hKmono : Monotone (fun n => truncatedDomain D r u₀ (uSeq n) a) := by
    intro m n hmn q ⟨p,hp,hq⟩
    exact ⟨p,⟨hp.1,hp.2.1.trans (hSeqmono hmn),hp.2.2.1,hp.2.2.2⟩,hq⟩
  have htr := fun n => mgH1Imp_truncation_integral hΛ hd hρ₀ hm hDp hv ha2 hu
    (huSeq n).1 (huSeq n).2 hρ hG hFG
  have hh := mgH1Imp_integrable_exhaustion hKm hKmono (fun n => (htr n).1)
    (fun q hq => hnn q (hunion ▸ hq)) (fun n => by rw [(htr n).2]; exact hbound _ (huSeq n))
  simpa only [hunion] using hh

end CriticalCollapse.Mgi284
