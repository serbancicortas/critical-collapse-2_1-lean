module

public import CriticalCollapse.Proofs.Reg41.Integrate

@[expose] public section

/-!
# B0-REG41, step R0: extension to `C₀⁻` from a bounded `∂_V` derivative

Tool for R0.2 (: `(r, ∂_V r)` extend continuously): a function on `ℛ^II`
whose `∂_V`-derivative is bounded on each `[u_in, u₁] × [V₁, 0)` (`V₁ ∈ (V_𝒞(u₁), 0)`) is
uniformly Lipschitz in `V` there, hence extends continuously to `ℛ^II ∪ C₀⁻`.
-/

namespace CriticalCollapse
namespace B0

open Set Filter Topology Elem

section Bounded

variable {n : ℕ} {Λ uIn : ℝ}

/-- Mean value bound on a vertical slice of `ℛ^II`. -/
theorem reg41_slice_lipschitz (hn : 1 ≤ n) (hΛ : Λ < 0) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (toUV n '' regionII n Λ uIn)) {u V1 M : ℝ} (hu : uIn ≤ u)
    (hu0 : u < 0) (hV1 : b0VC n Λ u < V1)
    (hM : ∀ V ∈ Ico V1 0, |partialV (toUV n '' regionII n Λ uIn) g (u, V)| ≤ M)
    {V V' : ℝ} (hV : V ∈ Ico V1 0) (hV' : V' ∈ Ico V1 0) :
    |g (u, V') - g (u, V)| ≤ M * |V' - V| := by
  have h := (convex_Ico V1 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => g (u, t)) (f' := fun t => partialV (toUV n '' regionII n Λ uIn) g (u, t))
    (fun t ht => (reg41_slice_hasDerivAt hn hΛ hg hu hu0 (lt_of_lt_of_le hV1 ht.1)
      ht.2).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hM t ht) hV hV'
  simpa only [Real.norm_eq_abs] using h

/-- Under a local `∂_V` bound, each vertical slice has a limit at `V = 0⁻`. -/
theorem reg41_slice_limit (hn : 1 ≤ n) (hΛ : Λ < 0) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (toUV n '' regionII n Λ uIn))
    (hb : ∀ u1 : ℝ, u1 < 0 → ∀ V1 ∈ Ioo (b0VC n Λ u1) 0, ∃ M : ℝ,
      ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, |partialV (toUV n '' regionII n Λ uIn) g p| ≤ M)
    {u : ℝ} (hu : uIn ≤ u) (hu0 : u < 0) :
    ∃ L : ℝ, Tendsto (fun V => g (u, V)) (𝓝[<] 0) (𝓝 L) := by
  have hVC : b0VC n Λ u < 0 := b0Vchart_neg (b0vC_neg n hΛ hu0)
  obtain ⟨M, hM⟩ := hb u hu0 (b0VC n Λ u / 2) ⟨by linarith, by linarith⟩
  have hlip : LipschitzOnWith (Real.toNNReal M) (fun V => g (u, V))
      (Ico (b0VC n Λ u / 2) 0) := by
    apply LipschitzOnWith.of_dist_le'
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    exact reg41_slice_lipschitz hn hΛ hg hu hu0 (by linarith)
      (fun V hV => hM (u, V) ⟨⟨hu, le_rfl⟩, hV⟩) hy hx
  obtain ⟨e, he, heq⟩ := hlip.extend_real
  refine ⟨e 0, ?_⟩
  have ht : Tendsto e (𝓝[<] 0) (𝓝 (e 0)) :=
    he.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show b0VC n Λ u / 2 < 0 by linarith)] with V hV
  exact (heq ⟨hV.1.le, hV.2⟩).symm

/-- R0 bounded-derivative extension lemma (tool for): if `g` is
differentiable on `ℛ^II` and `∂_V g` (within `ℛ^II`) is bounded on every
`[u_in, u₁] × [V₁, 0)` with `u₁ < 0`, `V₁ ∈ (V_𝒞(u₁), 0)`, then `g` extends continuously to
`ℛ^II ∪ C₀⁻`. -/
theorem reg41_extend_of_boundedPartialV (hn : 1 ≤ n) (hΛ : Λ < 0) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (toUV n '' regionII n Λ uIn))
    (hb : ∀ u1 : ℝ, u1 < 0 → ∀ V1 ∈ Ioo (b0VC n Λ u1) 0, ∃ M : ℝ,
      ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, |partialV (toUV n '' regionII n Λ uIn) g p| ≤ M) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn G g (toUV n '' regionII n Λ uIn) := by
  classical
  have hgc := hg.continuousOn
  have hL : ∀ u : ℝ, ∃ L : ℝ, uIn ≤ u → u < 0 →
      Tendsto (fun V => g (u, V)) (𝓝[<] 0) (𝓝 L) := by
    intro u
    by_cases h : uIn ≤ u ∧ u < 0
    · obtain ⟨L, hL⟩ := reg41_slice_limit hn hΛ hg hb h.1 h.2
      exact ⟨L, fun _ _ => hL⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose L hL using hL
  let G : ℝ × ℝ → ℝ := fun p => if p.2 = 0 then L p.1 else g p
  refine ⟨G, ?_, ?_⟩
  swap
  · intro p hp
    have := (reg41_R_props hp).2.2
    simp [G, this.ne]
  intro p hp
  by_cases hp2 : p.2 = 0
  · have hpC : uIn ≤ p.1 ∧ p.1 < 0 := by
      rcases hp with hp | hp
      · exact absurd hp2 (reg41_R_props hp).2.2.ne
      · exact ⟨hp.1, hp.2.1⟩
    obtain ⟨u1, hu1_def⟩ : ∃ u1, u1 = p.1 / 2 := ⟨_, rfl⟩
    have hu01 : p.1 < u1 := by rw [hu1_def]; linarith [hpC.2]
    have hu1 : u1 < 0 := by rw [hu1_def]; linarith [hpC.2]
    have huu : uIn ≤ u1 := by linarith [hpC.1]
    have hVC1 : b0VC n Λ u1 < 0 := b0Vchart_neg (b0vC_neg n hΛ hu1)
    obtain ⟨V1, hV1_def⟩ : ∃ V1, V1 = b0VC n Λ u1 / 2 := ⟨_, rfl⟩
    have hV1a : b0VC n Λ u1 < V1 := by rw [hV1_def]; linarith
    have hV10 : V1 < 0 := by rw [hV1_def]; linarith
    have hVCle : ∀ u ∈ Icc uIn u1, b0VC n Λ u < V1 := fun u hu =>
      lt_of_le_of_lt ((b0VC_strictMonoOn hn hΛ).monotoneOn
        (show u ∈ Iio 0 from lt_of_le_of_lt hu.2 hu1) (show u1 ∈ Iio 0 from hu1) hu.2) hV1a
    obtain ⟨M, hM⟩ := hb u1 hu1 V1 ⟨hV1a, hV10⟩
    obtain ⟨M', hM'_def⟩ : ∃ M', M' = max M 0 + 1 := ⟨_, rfl⟩
    have hM'pos : 0 < M' := by have := le_max_right M 0; rw [hM'_def]; linarith
    have hMM' : M ≤ M' := by have := le_max_left M 0; rw [hM'_def]; linarith
    have hlip : ∀ u ∈ Icc uIn u1, ∀ V ∈ Ico V1 0, ∀ V' ∈ Ico V1 0,
        |g (u, V') - g (u, V)| ≤ M' * |V' - V| := by
      intro u hu V hV V' hV'
      exact reg41_slice_lipschitz hn hΛ hg hu.1 (lt_of_le_of_lt hu.2 hu1) (hVCle u hu)
        (fun t ht => (hM (u, t) ⟨hu, ht⟩).trans hMM') hV hV'
    have hlim : ∀ u ∈ Icc uIn u1, ∀ V ∈ Ico V1 0, |g (u, V) - L u| ≤ M' * |V| := by
      intro u hu V hV
      have hT := hL u hu.1 (lt_of_le_of_lt hu.2 hu1)
      have h1 : Tendsto (fun V' => |g (u, V) - g (u, V')|) (𝓝[<] 0)
          (𝓝 |g (u, V) - L u|) :=
        (tendsto_const_nhds.sub hT).abs
      have h2 : Tendsto (fun V' : ℝ => M' * |V' - V|) (𝓝[<] 0) (𝓝 (M' * |0 - V|)) :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h3 : (fun V' => |g (u, V) - g (u, V')|) ≤ᶠ[𝓝[<] 0] (fun V' => M' * |V' - V|) := by
        filter_upwards [Ioo_mem_nhdsLT hV10] with V' hV'
        rw [abs_sub_comm]
        exact hlip u hu V hV V' ⟨hV'.1.le, hV'.2⟩
      have := le_of_tendsto_of_tendsto h1 h2 h3
      simpa using this
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hε8 : 0 < ε / (8 * M') := by positivity
    have hkey : M' * (ε / (8 * M')) = ε / 8 := by field_simp
    obtain ⟨Vs, hVs_def⟩ : ∃ Vs, Vs = max V1 (-(ε / (8 * M'))) := ⟨_, rfl⟩
    have hVs1 : V1 ≤ Vs := by rw [hVs_def]; exact le_max_left _ _
    have hVs0 : Vs < 0 := by rw [hVs_def]; exact max_lt hV10 (by linarith)
    have hVsb : M' * |Vs| ≤ ε / 8 := by
      have h1 : -(ε / (8 * M')) ≤ Vs := by rw [hVs_def]; exact le_max_right _ _
      rw [abs_of_neg hVs0, ← hkey]
      exact mul_le_mul_of_nonneg_left (by linarith) hM'pos.le
    have hmemS : ∀ u ∈ Icc uIn u1, ((u, Vs) : ℝ × ℝ) ∈ toUV n '' regionII n Λ uIn :=
      fun u hu => reg41_mem_R_of hn hΛ hu.1 (lt_of_le_of_lt hu.2 hu1)
        (lt_of_lt_of_le (hVCle u hu) hVs1) hVs0
    have hpu : p.1 ∈ Icc uIn u1 := ⟨hpC.1, hu01.le⟩
    have hseg : ContinuousWithinAt (fun u => g (u, Vs)) (Icc uIn u1) p.1 :=
      (hgc _ (hmemS p.1 hpu)).comp (f := fun u : ℝ => ((u, Vs) : ℝ × ℝ))
        (Continuous.continuousWithinAt (by fun_prop)) hmemS
    obtain ⟨δ1, hδ1, hδ1c⟩ := Metric.continuousWithinAt_iff.1 hseg (ε / 4) (by positivity)
    refine ⟨min δ1 (min (u1 - p.1) (min (-V1) (ε / (8 * M')))),
      lt_min hδ1 (lt_min (by linarith) (lt_min (by linarith) hε8)), ?_⟩
    intro x hx hxd
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, hp2, sub_zero] at hxd
    obtain ⟨hxd1, hxd2⟩ := hxd
    have hx1a : |x.1 - p.1| < δ1 := lt_of_lt_of_le hxd1 (min_le_left _ _)
    have hx1b : x.1 - p.1 < u1 - p.1 := lt_of_le_of_lt (le_abs_self _)
      (lt_of_lt_of_le hxd1 ((min_le_right _ _).trans (min_le_left _ _)))
    have hx2a : |x.2| < -V1 := lt_of_lt_of_le hxd2
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hx2b : |x.2| < ε / (8 * M') := lt_of_lt_of_le hxd2
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hx1 : uIn ≤ x.1 ∧ x.1 < 0 := by
      rcases hx with hx | hx
      · exact ⟨(reg41_R_props hx).1, (reg41_R_props hx).2.1⟩
      · exact ⟨hx.1, hx.2.1⟩
    have hx20 : x.2 ≤ 0 := by
      rcases hx with hx | hx
      · exact (reg41_R_props hx).2.2.le
      · exact hx.2.2.le
    have hxu : x.1 ∈ Icc uIn u1 := ⟨hx1.1, by linarith⟩
    have hx2V1 : V1 < x.2 := by have := neg_abs_le x.2; linarith
    have hGp : G p = L p.1 := by simp [G, hp2]
    have hA : |g (x.1, Vs) - g (p.1, Vs)| < ε / 4 := by
      have := hδ1c hxu (by rw [Real.dist_eq]; exact hx1a)
      rwa [Real.dist_eq] at this
    have hB : |g (p.1, Vs) - L p.1| ≤ ε / 8 := (hlim p.1 hpu Vs ⟨hVs1, hVs0⟩).trans hVsb
    have hC : |G x - g (x.1, Vs)| ≤ ε / 4 := by
      by_cases h0 : x.2 = 0
      · have hGx : G x = L x.1 := by simp [G, h0]
        rw [hGx, abs_sub_comm]
        exact (hlim x.1 hxu Vs ⟨hVs1, hVs0⟩).trans (by linarith)
      · have hGx : G x = g x := by simp [G, h0]
        have hlt : x.2 < 0 := lt_of_le_of_ne hx20 h0
        rw [hGx]
        have h1 := hlip x.1 hxu Vs ⟨hVs1, hVs0⟩ x.2 ⟨hx2V1.le, hlt⟩
        have htri : |x.2 - Vs| ≤ |x.2| + |Vs| :=
          abs_le.2 ⟨by linarith [neg_abs_le x.2, le_abs_self Vs],
            by linarith [le_abs_self x.2, neg_abs_le Vs]⟩
        have h8 : M' * |x.2| ≤ ε / 8 := by
          rw [← hkey]; exact mul_le_mul_of_nonneg_left hx2b.le hM'pos.le
        calc |g x - g (x.1, Vs)| = |g (x.1, x.2) - g (x.1, Vs)| := rfl
          _ ≤ M' * |x.2 - Vs| := h1
          _ ≤ M' * (|x.2| + |Vs|) := mul_le_mul_of_nonneg_left htri hM'pos.le
          _ ≤ ε / 4 := by linarith
    rw [Real.dist_eq, hGp]
    calc |G x - L p.1|
        = |(G x - g (x.1, Vs)) + (g (x.1, Vs) - g (p.1, Vs)) + (g (p.1, Vs) - L p.1)| := by
          congr 1; ring
      _ ≤ |G x - g (x.1, Vs)| + |g (x.1, Vs) - g (p.1, Vs)| + |g (p.1, Vs) - L p.1| :=
          abs_add_three _ _ _
      _ < ε := by linarith
  · have hpR : p ∈ toUV n '' regionII n Λ uIn := by
      rcases hp with hp | hp
      · exact hp
      · exact absurd hp.2.2 hp2
    have hev : G =ᶠ[𝓝 p] g := by
      filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp2] with x hx
      simp [G, hx]
    have hnc : p ∉ closure (coneC0minus uIn) := by
      intro hcl
      have hsub : closure (coneC0minus uIn) ⊆ {q : ℝ × ℝ | q.2 = 0} :=
        closure_minimal (fun q hq => hq.2.2) (isClosed_eq continuous_snd continuous_const)
      exact hp2 (hsub hcl)
    have hgw : ContinuousWithinAt g (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) p :=
      continuousWithinAt_union.2 ⟨hgc p hpR, continuousWithinAt_of_notMem_closure hnc⟩
    exact hgw.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds

end Bounded

end B0
end CriticalCollapse
