module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Proofs.B0.Mono

@[expose] public section

/-!
# B0-MONO: no trapped circle in `ℛ^I ∪ ℛ^II`

Graph node B0-MONO. On
`𝒟 = {u_in ≤ u ≤ v < 0}` (`= ℛ^I ∪ ℛ^II` by B0-REGIONS), a `C²` solution of (wave r)
`2 ∂_u∂_v r = Λ Ω² r` with `Λ < 0`, `Ω² > 0`, `r = 0` and `∂_v r = ½` on `Γ` satisfies
`∂_v r(u,v) = ½ + (|Λ|/2) ∫_u^v (Ω² r)(u',v) du' ≥ ½` and `r(u,v) ≥ (v-u)/2`.

The proof is the continuity argument of L.413–L.422: the set
`A = {v̄ ∈ [u_in,0) : r ≥ 0 on 𝒟_v̄}` (landed as `b0MonoA`) contains `u_in` (step 1), is
closed (step 2, continuity of `r`), and open (step 4, landed as `b0MonoOpenNearCentre`);
a supremum argument gives `A = [u_in, 0)`, and step 3 (landed as `b0Mono_step3`) then holds on
all of `𝒟` (step 5). Partials are the frozen within-domain carriers `partialU 𝒟`, `partialV 𝒟`.
-/

namespace CriticalCollapse
namespace B0

open Set

section MonoFull

variable {uIn Λ : ℝ} {Ω2 r : ℝ × ℝ → ℝ}

lemma b0Dle_mono {a b : ℝ} (hab : a ≤ b) : b0Dle uIn a ⊆ b0Dle uIn b :=
  fun _ hp => ⟨hp.1, le_trans hp.2 hab⟩

/-- Steps 1, 2 and 4 of B0-MONO (L.413–L.421): `A = [u_in, 0)`. -/
lemma b0MonoA_eq (hΛ : Λ < 0) (hr : ContDiffOn ℝ 2 r (b0D uIn))
    (hΩ : ∀ p ∈ b0D uIn, 0 < Ω2 p)
    (hwave : ∀ p ∈ b0D uIn, 2 * partialU (b0D uIn) (partialV (b0D uIn) r) p = Λ * Ω2 p * r p)
    (hΓr : ∀ u ∈ Ico uIn 0, r (u, u) = 0)
    (hΓv : ∀ u ∈ Ico uIn 0, partialV (b0D uIn) r (u, u) = 1 / 2)
    {c : ℝ} (hc : c ∈ Ico uIn 0) : c ∈ b0MonoA uIn r := by
  obtain ⟨hc1, hc2⟩ := hc
  set T : Set ℝ := {t | t ∈ Icc uIn c ∧ t ∈ b0MonoA uIn r} with hT
  -- step 1 (base): `u_in ∈ A`, since `𝒟_{u_in} = {(u_in, u_in)}`
  have hbase : uIn ∈ T := by
    refine ⟨⟨le_refl _, hc1⟩, ⟨le_refl _, lt_of_le_of_lt hc1 hc2⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨⟨h1, h2, h3⟩, h4⟩
    have hu : u = uIn := le_antisymm (le_trans h2 h4) h1
    have hv : v = uIn := le_antisymm h4 (le_trans h1 h2)
    rw [hu, hv, hΓr uIn ⟨le_refl _, lt_of_le_of_lt hc1 hc2⟩]
  have hTne : T.Nonempty := ⟨uIn, hbase⟩
  have hTbdd : BddAbove T := ⟨c, fun t ht => ht.1.2⟩
  set s := sSup T with hs
  have hs1 : uIn ≤ s := le_csSup hTbdd hbase
  have hs2 : s ≤ c := csSup_le hTne (fun t ht => ht.1.2)
  have hs0 : s < 0 := lt_of_le_of_lt hs2 hc2
  -- `r ≥ 0` on `𝒟_t` for every `t < s`
  have hbelow : ∀ p ∈ b0D uIn, p.2 < s → 0 ≤ r p := by
    intro p hp hps
    obtain ⟨t, htT, hpt⟩ := exists_lt_of_lt_csSup hTne hps
    exact htT.2.2 p ⟨hp, hpt.le⟩
  -- step 2 (closedness): `s ∈ A`
  have hK := isCompact_b0Dle (uIn := uIn) hs0
  have hKD : b0Dle uIn s ⊆ b0D uIn := inter_subset_left
  have hrK : ContinuousOn r (b0Dle uIn s) := hr.continuousOn.mono hKD
  have hclosed : IsClosed (b0Dle uIn s ∩ r ⁻¹' Ici 0) :=
    hrK.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
  have hsA : s ∈ b0MonoA uIn r := by
    refine ⟨⟨hs1, hs0⟩, ?_⟩
    rintro ⟨u, v⟩ hp
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
    simp only at h1 h2 h3
    have h4' : v ≤ s := h4
    rcases lt_or_eq_of_le h4' with hvs | hvs
    · exact hbelow (u, v) ⟨h1, h2, h3⟩ hvs
    · rw [hvs] at h2 h3 ⊢
      rcases lt_or_eq_of_le h2 with huv | huv
      · -- approximate `(u, s)` by `(u, s - t)` from below
        have hmem : (u, s) ∈ closure (b0Dle uIn s ∩ r ⁻¹' Ici 0) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          set t := min (ε / 2) (s - u) with ht
          have ht0 : 0 < t := lt_min (by linarith) (by linarith)
          have htu : t ≤ s - u := min_le_right _ _
          have hte : t ≤ ε / 2 := min_le_left _ _
          have hqD : (u, s - t) ∈ b0D uIn := ⟨h1, by simp only; linarith, by simp only; linarith⟩
          refine ⟨(u, s - t), ⟨⟨hqD, (show s - t ≤ s by linarith)⟩, ?_⟩, ?_⟩
          · exact hbelow (u, s - t) hqD (by simp only; linarith)
          · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            simp only [sub_self, abs_zero, sub_sub_cancel, abs_of_pos ht0]
            rw [max_lt_iff]
            constructor <;> linarith
        rw [hclosed.closure_eq] at hmem
        exact hmem.2
      · rw [huv, hΓr s ⟨le_trans h1 h2, h3⟩]
  -- step 4 (openness) and the supremum argument: `s = c`
  have hsc : s = c := by
    by_contra hne
    have hlt : s < c := lt_of_le_of_ne hs2 hne
    obtain ⟨δ, hδ, hδle, _, _, hδA⟩ :=
      b0MonoOpenNearCentre hΛ hr hΩ hwave hΓr hΓv hsA (δ0 := c - s) (by linarith)
        (by linarith)
    have hmemT : s + δ ∈ T := ⟨⟨by linarith, by linarith⟩, hδA⟩
    have := le_csSup hTbdd hmemT
    linarith
  rw [← hsc]
  exact hsA

/-- Graph node B0-MONO: let `r` be a `C²` solution of
(wave r) `2 ∂_u∂_v r = Λ Ω² r` on `𝒟 = {u_in ≤ u ≤ v < 0}` with `Λ < 0`, `Ω² > 0` on `𝒟`, and
`r = 0`, `∂_v r = ½` on `Γ = {u = v}`. Then for all `(u,v) ∈ 𝒟`,
`∂_v r(u,v) = ½ + (|Λ|/2) ∫_u^v (Ω² r)(u',v) du'`, `∂_v r(u,v) ≥ ½` and `r(u,v) ≥ (v-u)/2`. -/
theorem b0Mono (hΛ : Λ < 0) (hr : ContDiffOn ℝ 2 r (b0D uIn))
    (hΩ : ∀ p ∈ b0D uIn, 0 < Ω2 p)
    (hwave : ∀ p ∈ b0D uIn, 2 * partialU (b0D uIn) (partialV (b0D uIn) r) p = Λ * Ω2 p * r p)
    (hΓr : ∀ u ∈ Ico uIn 0, r (u, u) = 0)
    (hΓv : ∀ u ∈ Ico uIn 0, partialV (b0D uIn) r (u, u) = 1 / 2) :
    ∀ p ∈ b0D uIn,
      partialV (b0D uIn) r p = 1 / 2 + (|Λ| / 2) * ∫ u' in p.1..p.2, Ω2 (u', p.2) * r (u', p.2) ∧
      1 / 2 ≤ partialV (b0D uIn) r p ∧
      (p.2 - p.1) / 2 ≤ r p := by
  rintro ⟨u, v⟩ hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at h1 h2 h3 ⊢
  have huIn : uIn < 0 := lt_of_le_of_lt (le_trans h1 h2) h3
  have hD := uniqueDiffOn_b0D huIn
  set g := partialV (b0D uIn) r with hg
  -- step 5: `A = [u_in, 0)`, so step 3 holds on all of `𝒟`
  have hhalf : ∀ q ∈ b0D uIn, 1 / 2 ≤ g q := by
    intro q hq
    have hA := b0MonoA_eq hΛ hr hΩ hwave hΓr hΓv
      (c := q.2) ⟨le_trans hq.1 hq.2.1, hq.2.2⟩
    exact b0Mono_step3 huIn hΛ hr hΩ hwave hΓv hA.2 (u := q.1) (v := q.2) ⟨hq, (show q.2 ≤ q.2 from le_refl _)⟩
  -- the formula, integrating (wave r) along the ingoing segment `{(u', v) : u ≤ u' ≤ v}`
  have hmaps : MapsTo (fun s : ℝ => (s, v)) (Icc u v) (b0D uIn) :=
    fun s hs => ⟨le_trans h1 hs.1, hs.2, h3⟩
  have hgc : ContinuousOn g (b0D uIn) :=
    (DoubleNull.contDiffOn_partialV (n := 1) (hr.of_le (by norm_num)) hD).continuousOn
  have hg2c : ContinuousOn (partialU (b0D uIn) g) (b0D uIn) :=
    (DoubleNull.contDiffOn_partialU (n := 0)
      (DoubleNull.contDiffOn_partialV (n := 1) (hr.of_le (by norm_num)) hD) hD).continuousOn
  have hFTC : ∫ s in u..v, partialU (b0D uIn) g (s, v) = g (v, v) - g (u, v) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2
      (hgc.comp (by fun_prop) hmaps)
    · intro x hx
      have hxD : (x, v) ∈ b0D uIn := hmaps (Ioo_subset_Icc_self hx)
      exact (hasDerivWithinAt_uslice (DoubleNull.differentiableWithinAt_partialV hr hD hxD)
        hmaps).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    · exact ((hg2c.comp (by fun_prop) hmaps)).intervalIntegrable_of_Icc h2
  have hcongr : ∫ s in u..v, partialU (b0D uIn) g (s, v) =
      ∫ s in u..v, (Λ / 2) * (Ω2 (s, v) * r (s, v)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h2] at hx
    have hw := hwave (x, v) (hmaps hx)
    simp only
    linarith
  rw [hcongr, intervalIntegral.integral_const_mul] at hFTC
  have hvv : g (v, v) = 1 / 2 := hΓv v ⟨le_trans h1 h2, h3⟩
  have habs : |Λ| = -Λ := abs_of_neg hΛ
  refine ⟨?_, hhalf (u, v) ⟨h1, h2, h3⟩, ?_⟩
  · rw [habs]
    linarith
  · -- `r(u,v) = ∫_u^v ∂_v r(u,s) ds ≥ (v-u)/2` along the outgoing segment `{u} × [u,v]`
    have hmaps' : MapsTo (fun s : ℝ => (u, s)) (Icc u v) (b0D uIn) :=
      fun s hs => ⟨h1, hs.1, lt_of_le_of_lt hs.2 h3⟩
    have hmono : MonotoneOn (fun s => r (u, s) - s / 2) (Icc u v) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
        (((hr.continuousOn).comp (by fun_prop) hmaps').sub (by fun_prop))
        (f' := fun s => g (u, s) - 1 / 2)
      · intro x hx
        rw [interior_Icc] at hx ⊢
        have hxD : (u, x) ∈ b0D uIn := hmaps' (Ioo_subset_Icc_self hx)
        have h1' := hasDerivWithinAt_vslice
          ((hr.differentiableOn (by norm_num)) _ hxD) (hmaps'.mono_left Ioo_subset_Icc_self)
        exact h1'.sub ((hasDerivWithinAt_id x _).div_const 2)
      · intro x hx
        rw [interior_Icc] at hx
        have := hhalf (u, x) (hmaps' (Ioo_subset_Icc_self hx))
        show 0 ≤ g (u, x) - 1 / 2
        linarith
    have := hmono ⟨le_refl u, h2⟩ ⟨h2, le_refl v⟩ h2
    have hru : r (u, u) = 0 := hΓr u ⟨h1, lt_of_le_of_lt h2 h3⟩
    simp only [hru] at this
    linarith

end MonoFull

end B0
end CriticalCollapse
