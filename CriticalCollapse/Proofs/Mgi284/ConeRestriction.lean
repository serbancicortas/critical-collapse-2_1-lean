module

public import CriticalCollapse.Proofs.Mgi284.ImprovedOwner
public import CriticalCollapse.Proofs.Mgi284.Shrink2

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#shrink-2`: the whole
source Bondi cone is measurable, as a countable union of compact truncations. -/
theorem mgH2_bondiDomain_measurable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) :
    MeasurableSet (bondiDomain D r u₀ a) := by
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
  rw [← hunion]
  exact MeasurableSet.iUnion hKm

/-- Graph node `MG-H2#shrink-2`: source slice
supremum plus bulk bounds restrict to a later cone, with the original constant.
This measure-theoretic intermediate requires the bounded slice family already
proved by the finite energy estimate. -/
theorem mgH2_energy_restrict {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u₀ u₂ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hu : u₀ ∈ Ico 0 a) (hu₂ : u₂ ∈ Ico u₀ a)
    {F : ℝ × ℝ → ℝ} {S : ℝ → ℝ}
    (hi : IntegrableOn F (bondiDomain D r u₀ a) volume)
    (hn : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ F q)
    (hSb : BddAbove (S '' Ico u₀ a)) :
    IntegrableOn F (bondiDomain D r u₂ a) volume ∧
      sSup (S '' Ico u₂ a) + (∫ q in bondiDomain D r u₂ a, F q) ≤
        sSup (S '' Ico u₀ a) + ∫ q in bondiDomain D r u₀ a, F q := by
  have hsub : bondiDomain D r u₂ a ⊆ bondiDomain D r u₀ a := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,⟨hu₂.1.trans hp.1,hp.2⟩,rfl⟩
  have hSsub : S '' Ico u₂ a ⊆ S '' Ico u₀ a := image_mono (Ico_subset_Ico_left hu₂.1)
  have hs : sSup (S '' Ico u₂ a) ≤ sSup (S '' Ico u₀ a) :=
    csSup_le_csSup hSb ⟨S u₂,u₂,⟨le_rfl,hu₂.2⟩,rfl⟩ hSsub
  have hbulk : (∫ q in bondiDomain D r u₂ a, F q) ≤ ∫ q in bondiDomain D r u₀ a, F q :=
    setIntegral_mono_set hi (ae_restrict_of_forall_mem (mgH2_bondiDomain_measurable hΛ hd hDp hu) hn)
      (Eventually.of_forall hsub)
  exact ⟨hi.mono_set hsub,add_le_add hs hbulk⟩

end CriticalCollapse.Mgi284
