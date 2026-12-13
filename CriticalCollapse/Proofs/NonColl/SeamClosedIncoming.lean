module

public import CriticalCollapse.Proofs.NonColl.SeamTangentialTraces

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter DoubleNull
open scoped Topology NNReal

/-- Extend the joint tangential trace to the endpoints of the incoming interval.
The uniform transverse bound on the interior persists at the endpoints by
continuity on each regular transverse slice. -/
private theorem closedIncoming_trace {a b v₀ : ℝ} {J : Set ℝ} {K : ℝ≥0}
    {G N : ℝ × ℝ → ℝ}
    (hab : a < b) (hJ : Convex ℝ J) (hv₀ : v₀ ∈ closure J)
    (hG : ContinuousOn G (Icc a b ×ˢ J))
    (hV : ∀ u ∈ Ioo a b, ∀ v ∈ J, HasDerivWithinAt (fun y => G (u,y)) (N (u,v)) J v)
    (hBound : ∀ u ∈ Ioo a b, ∀ v ∈ J, ‖N (u,v)‖₊ ≤ K) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc a b) ∧
      ∀ u ∈ Icc a b, Tendsto G (𝓝[Icc a b ×ˢ J] (u,v₀)) (𝓝 (L u)) := by
  let I := Icc a b
  have hbot : NeBot (𝓝[J] v₀) := mem_closure_iff_nhdsWithin_neBot.mp hv₀
  have hLip (u) (hu : u ∈ I) : LipschitzOnWith K (fun v => G (u,v)) J := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    have hcont (t) (ht : t ∈ J) : ContinuousOn (fun x => G (x,t)) I :=
      hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,ht⟩)
    have hc : closure (Ioo a b) = I := closure_Ioo hab.ne
    apply le_on_closure (s := Ioo a b) (f := fun x => dist (G (x,v)) (G (x,w)))
      (g := fun _ => (K : ℝ) * dist v w) _ _ continuousOn_const (hc ▸ hu)
    · intro x hx
      exact LipschitzOnWith.dist_le_mul
        (hJ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hV x hx) (hBound x hx)) v hv w hw
    · rw [hc]
      simpa only [Real.dist_eq, Pi.sub_apply] using ((hcont v hv).sub (hcont w hw)).abs
  classical
  let g : ℝ → ℝ → ℝ := fun u => if hu : u ∈ I then
    ((hLip u hu).extend_real).choose else 0
  let L : ℝ → ℝ := fun u => g u v₀
  have hg (u) (hu : u ∈ I) : LipschitzWith K (g u) ∧ EqOn (fun v => G (u,v)) (g u) J := by
    simpa only [g, dite_eq_left hu] using ((hLip u hu).extend_real).choose_spec
  have hUniform : TendstoUniformlyOn (fun v u => G (u,v)) L (𝓝[J] v₀) I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    have hDen : 0 < (K : ℝ) + 1 := by positivity
    have hsmall : ∀ᶠ v in 𝓝[J] v₀, v ∈ Metric.ball v₀ (e / ((K : ℝ) + 1)) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds v₀ (div_pos he hDen))
    filter_upwards [self_mem_nhdsWithin (a := v₀) (s := J), hsmall] with v hv hve u hu
    have hdist : dist v v₀ < e / ((K : ℝ) + 1) := hve
    have hle := (hg u hu).1.dist_le_mul v₀ v
    rw [dist_comm v₀ v, ← (hg u hu).2 hv] at hle
    change dist (g u v₀) (G (u,v)) < e
    refine hle.trans_lt ?_
    have hmul := (lt_div_iff₀ hDen).mp hdist
    nlinarith only [hmul, dist_nonneg (x := v) (y := v₀)]
  have hside : ∀ᶠ v in 𝓝[J] v₀, v ∈ J := self_mem_nhdsWithin
  have hL : ContinuousOn L I :=
    hUniform.continuousOn (hside.frequently.mono fun v hv =>
      hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,hv⟩))
  refine ⟨L, hL, fun u hu => ?_⟩
  have hfst : Tendsto Prod.fst (𝓝[I ×ˢ J] (u,v₀)) (𝓝[I] u) := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst
  have hsnd : Tendsto Prod.snd (𝓝[I ×ˢ J] (u,v₀)) (𝓝[J] v₀) := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_snd
  have hJoint : TendstoUniformlyOn (fun (p : ℝ × ℝ) x => G (x,p.2)) L
      (𝓝[I ×ˢ J] (u,v₀)) I :=
    Metric.tendstoUniformlyOn_iff.mpr fun e he => hsnd.eventually
      (Metric.tendstoUniformlyOn_iff.mp hUniform e he)
  exact hJoint.tendsto_comp (hL u hu) hfst

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, incoming traces on a closed segment).
The two cubic traces agree on the closed incoming interval, including an
endpoint at the initial cone, by differentiating the common quadratic
trace on the interior and then using continuity at the endpoints. -/
theorem seamC3S1_closedIncomingTraces
    {a b v₀ : ℝ} {J₁ J₂ : Set ℝ} {K₁ K₂ : ℝ≥0}
    {F G₁ G₂ N₁ N₂ : ℝ × ℝ → ℝ}
    (hab : a < b) (hJ₁ : Convex ℝ J₁) (hJ₂ : Convex ℝ J₂)
    (hv₁ : v₀ ∈ closure J₁) (hv₂ : v₀ ∈ closure J₂)
    (hG₁ : ContinuousOn G₁ (Icc a b ×ˢ J₁)) (hG₂ : ContinuousOn G₂ (Icc a b ×ˢ J₂))
    (hF₁ : ∀ u ∈ Ioo a b, Tendsto (fun v => F (u,v)) (𝓝[J₁] v₀) (𝓝 (F (u,v₀))))
    (hF₂ : ∀ u ∈ Ioo a b, Tendsto (fun v => F (u,v)) (𝓝[J₂] v₀) (𝓝 (F (u,v₀))))
    (hU₁ : ∀ u ∈ Ioo a b, ∀ v ∈ J₁, HasDerivAt (fun x => F (x,v)) (G₁ (u,v)) u)
    (hU₂ : ∀ u ∈ Ioo a b, ∀ v ∈ J₂, HasDerivAt (fun x => F (x,v)) (G₂ (u,v)) u)
    (hV₁ : ∀ u ∈ Ioo a b, ∀ v ∈ J₁, HasDerivWithinAt (fun y => G₁ (u,y)) (N₁ (u,v)) J₁ v)
    (hV₂ : ∀ u ∈ Ioo a b, ∀ v ∈ J₂, HasDerivWithinAt (fun y => G₂ (u,y)) (N₂ (u,v)) J₂ v)
    (hB₁ : ∀ u ∈ Ioo a b, ∀ v ∈ J₁, ‖N₁ (u,v)‖₊ ≤ K₁)
    (hB₂ : ∀ u ∈ Ioo a b, ∀ v ∈ J₂, ‖N₂ (u,v)‖₊ ≤ K₂) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc a b) ∧ ∀ u ∈ Icc a b,
      Tendsto G₁ (𝓝[Icc a b ×ˢ J₁] (u,v₀)) (𝓝 (L u)) ∧
      Tendsto G₂ (𝓝[Icc a b ×ˢ J₂] (u,v₀)) (𝓝 (L u)) := by
  have hIdentify {J : Set ℝ} {K : ℝ≥0} {G N : ℝ × ℝ → ℝ}
      (hJ : Convex ℝ J) (hv : v₀ ∈ closure J)
      (hG : ContinuousOn G (Icc a b ×ˢ J))
      (hF : ∀ u ∈ Ioo a b, Tendsto (fun v => F (u,v)) (𝓝[J] v₀) (𝓝 (F (u,v₀))))
      (hU : ∀ u ∈ Ioo a b, ∀ v ∈ J, HasDerivAt (fun x => F (x,v)) (G (u,v)) u)
      (hV : ∀ u ∈ Ioo a b, ∀ v ∈ J, HasDerivWithinAt (fun y => G (u,y)) (N (u,v)) J v)
      (hB : ∀ u ∈ Ioo a b, ∀ v ∈ J, ‖N (u,v)‖₊ ≤ K) :
      ∃ L : ℝ → ℝ, ContinuousOn L (Icc a b) ∧
        (∀ u ∈ Icc a b, Tendsto G (𝓝[Icc a b ×ˢ J] (u,v₀)) (𝓝 (L u))) ∧
        EqOn L (fun u => deriv (fun x => F (x,v₀)) u) (Ioo a b) := by
    obtain ⟨L, hL, ht⟩ := closedIncoming_trace hab hJ hv hG hV hB
    refine ⟨L, hL, ht, fun u hu => ?_⟩
    have hcont (v) (hvj : v ∈ J) : ContinuousOn (fun u => G (u,v)) (Ioo a b) :=
      hG.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨Ioo_subset_Icc_self hx,hvj⟩)
    have hFromInterior := (seamC3S1_tangentialTraceOfNormalBound isOpen_Ioo hJ hv
      hcont hF hU hV hB u hu).2
    have hmem : (u,v₀) ∈ closure (Ioo a b ×ˢ J) := by
      rw [closure_prod_eq]
      exact ⟨subset_closure hu,hv⟩
    have : NeBot (𝓝[Ioo a b ×ˢ J] (u,v₀)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem
    exact tendsto_nhds_unique
      ((ht u (Ioo_subset_Icc_self hu)).mono_left
        (nhdsWithin_mono _ (prod_mono Ioo_subset_Icc_self Subset.rfl)))
      hFromInterior
  obtain ⟨L₁, hc₁, ht₁, he₁⟩ := hIdentify hJ₁ hv₁ hG₁ hF₁ hU₁ hV₁ hB₁
  obtain ⟨L₂, hc₂, ht₂, he₂⟩ := hIdentify hJ₂ hv₂ hG₂ hF₂ hU₂ hV₂ hB₂
  have hclosure := closure_Ioo hab.ne
  have hEq : EqOn L₁ L₂ (Icc a b) := by
    exact EqOn.of_subset_closure (fun u hu => (he₁ hu).trans (he₂ hu).symm)
      hc₁ hc₂ Ioo_subset_Icc_self (hclosure ▸ Subset.rfl)
  refine ⟨L₁, hc₁, fun u hu => ⟨ht₁ u hu, ?_⟩⟩
  rw [hEq hu]
  exact ht₂ u hu

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, actual closed-interval jets).
The commuted wave equation gives the transverse derivative of each
third incoming jet. The two limits of these jets match along a closed
rectangular segment of the seam, up to the initial-cone boundary. -/
theorem seamC3S1_closedIncomingField
    {D S T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {a b v₀ : ℝ} {J₁ J₂ : Set ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hline : MapsTo (fun u => (u,v₀)) (Icc a b) D)
    (hJ₁ : IsOpen J₁) (hJ₂ : IsOpen J₂) (hc₁ : Convex ℝ J₁) (hc₂ : Convex ℝ J₂)
    (hv₁ : v₀ ∈ closure J₁) (hv₂ : v₀ ∈ closure J₂)
    (hside : ∀ A : Set (ℝ × ℝ), A = S ∨ A = T →
      A ⊆ D ∧ UniqueDiffOn ℝ A ∧ A ⊆ closure (interior A) ∧ ContDiffOn ℝ 3 f A ∧
        ContDiffOn ℝ 2 (partialU A (partialV A f)) A)
    (hrect₁ : Icc a b ×ˢ J₁ ⊆ S) (hrect₂ : Icc a b ×ˢ J₂ ⊆ T)
    (hbound₁ : ∃ K : ℝ≥0, ∀ q ∈ Ioo a b ×ˢ J₁,
      ‖(partialU S)^[3] (partialV S f) q‖₊ ≤ K)
    (hbound₂ : ∃ K : ℝ≥0, ∀ q ∈ Ioo a b ×ˢ J₂,
      ‖(partialU T)^[3] (partialV T f) q‖₊ ≤ K) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc a b) ∧ ∀ u ∈ Icc a b,
      Tendsto ((partialU S)^[3] f) (𝓝[Icc a b ×ˢ J₁] (u,v₀)) (𝓝 (L u)) ∧
      Tendsto ((partialU T)^[3] f) (𝓝[Icc a b ×ˢ J₂] (u,v₀)) (𝓝 (L u)) := by
  let F := (partialU D)^[2] f
  have hF : ContinuousOn F D := by
    exact (GGGou2.contDiffOn_iterate_partialU hD 2 0 (by simpa using hf)).continuousOn
  have hpatch (A : Set (ℝ × ℝ)) (hA : A = S ∨ A = T) (J : Set ℝ)
      (hJ : IsOpen J) (hrect : Icc a b ×ˢ J ⊆ A) :
      ContinuousOn ((partialU A)^[3] f) (Icc a b ×ˢ J) ∧
      (∀ u ∈ Ioo a b, Tendsto (fun v => F (u,v)) (𝓝[J] v₀) (𝓝 (F (u,v₀)))) ∧
      (∀ u ∈ Ioo a b, ∀ v ∈ J,
        HasDerivAt (fun x => F (x,v)) (((partialU A)^[3] f) (u,v)) u) ∧
      (∀ u ∈ Ioo a b, ∀ v ∈ J, HasDerivWithinAt (fun y => ((partialU A)^[3] f) (u,y))
        (((partialU A)^[3] (partialV A f)) (u,v)) J v) := by
    obtain ⟨hAD, hAunique, hAcl, hAf, hAmixed⟩ := hside A hA
    have hInt : Ioo a b ×ˢ J ⊆ interior A := interior_maximal
      ((Set.prod_mono Ioo_subset_Icc_self Subset.rfl).trans hrect) (isOpen_Ioo.prod hJ)
    refine ⟨((GGGou2.contDiffOn_iterate_partialU hAunique 3 0
      (by simpa using hAf)).continuousOn).mono hrect, ?_, ?_, ?_⟩
    · intro u hu
      have ht₀ : Continuous (fun v : ℝ => (u,v)) := continuous_const.prodMk continuous_id
      have ht : Tendsto (fun v : ℝ => (u,v)) (𝓝[J] v₀) (𝓝[D] (u,v₀)) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun v hv =>
            hAD (hrect ⟨Ioo_subset_Icc_self hu,hv⟩)⟩
      exact (hF _ (hline (Ioo_subset_Icc_self hu))).tendsto.comp ht
    · intro u hu v hv
      have hreg : ContDiffOn ℝ 1 ((partialU A)^[2] f) A :=
        GGGou2.contDiffOn_iterate_partialU hAunique 2 1 (by simpa using hAf)
      have hp := hInt (show (u,v) ∈ Ioo a b ×ˢ J from ⟨hu,hv⟩)
      have hd := RiEps.interior_partialU_slice
        (hreg.differentiableOn (by norm_num) _ (interior_subset hp)) hp
      rw [← Function.iterate_succ_apply' (partialU A) 2 f] at hd
      apply hd.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      simpa only [Function.iterate_zero_apply] using
        (mainNoncollapsing_mixedJetRestrict hAD hAunique hD 2 0
          (by simpa using hf) (hrect ⟨Ioo_subset_Icc_self hx,hv⟩)).symm
    · intro u hu v hv
      have hp := hInt (show (u,v) ∈ Ioo a b ×ˢ J from ⟨hu,hv⟩)
      have hd := RiEps.thirdU_slice_of_mixed_regular hAunique hAcl hAf
        (fun q hq => hAmixed q (interior_subset hq)) hp
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
        hd.hasDerivWithinAt (s := J)
  obtain ⟨K₁, hK₁⟩ := hbound₁
  obtain ⟨K₂, hK₂⟩ := hbound₂
  obtain ⟨hcont₁, hF₁, hU₁, hV₁⟩ := hpatch S (Or.inl rfl) J₁ hJ₁ hrect₁
  obtain ⟨hcont₂, hF₂, hU₂, hV₂⟩ := hpatch T (Or.inr rfl) J₂ hJ₂ hrect₂
  exact seamC3S1_closedIncomingTraces hab hc₁ hc₂ hv₁ hv₂ hcont₁ hcont₂ hF₁ hF₂ hU₁ hU₂
    hV₁ hV₂ (fun u hu v hv => hK₁ _ ⟨hu,hv⟩) (fun u hu v hv => hK₂ _ ⟨hu,hv⟩)

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, incoming wave estimates).
On a compact positive-radius rectangle the common C² solution controls
the lower terms in the commuted equations. A regular transverse level
then bounds the incoming cubic of the scalar throughout one side and
gives transverse derivative bounds for both the scalar and log lapse. -/
theorem seamC3S1_incomingNormalBoundsOnRectangle
    {D A : Set (ℝ × ℝ)} {a b l h Λ : ℝ} {J : Set ℝ} {w : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q)
    (hside : IsDoubleNullSolution 3 Λ A Ω r φ) (hAD : A ⊆ D)
    (hAcl : A ⊆ closure (interior A)) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hw : w ∈ J) (hJsub : J ⊆ Icc l h)
    (hrect : Icc a b ×ˢ Icc l h ⊆ D) (hAside : Icc a b ×ˢ J ⊆ A) :
    let L := fun q => Real.log (Ω q)
    ∃ K : ℝ≥0, ∀ q ∈ Ioo a b ×ˢ J,
      ‖(partialU A)^[3] (partialV A φ) q‖₊ ≤ K ∧
      ‖(partialU A)^[3] (partialV A L) q‖₊ ≤ K := by
  intro L
  let U := partialU A
  let V := partialV A
  let u := partialU D
  let v := partialV D
  let M := fun q => -(u r q * v φ q + v r q * u φ q) / (2 * r q)
  let F := fun q => (-4 * u (u r) q * M q - 5 * u r q * u M q -
    u (u (u r)) q * v φ q - u (u (v r)) q * u φ q -
    2 * u (v r) q * u (u φ) q) / (2 * Real.sqrt (r q))
  let H := fun q => -2 * u (u φ) q * M q - u φ q * u M q + (Λ / 2) * u (u Ω) q
  let X := U (U (U φ))
  let W := fun q => Real.sqrt (r q) * X q
  let R := Icc a b ×ˢ Icc l h
  let S := Ioo a b ×ˢ J
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hAR : S ⊆ R := Set.prod_mono Ioo_subset_Icc_self hJsub
  have hAS : S ⊆ A := (Set.prod_mono Ioo_subset_Icc_self Subset.rfl).trans hAside
  have hInt : S ⊆ interior A := interior_maximal hAS (isOpen_Ioo.prod hJ)
  obtain ⟨_, hD, hΩ, hr, hφ, _, heq⟩ := hcommon
  have hU := hside.2.1
  have hPosA (q) (hq : q ∈ A) := hrpos q (hAD hq)
  have hjet {f : ℝ × ℝ → ℝ} (i j : ℕ) (hf : ContDiffOn ℝ (i + j : ℕ) f D)
      {q : ℝ × ℝ} (hq : q ∈ A) := mainNoncollapsing_mixedJetRestrict hAD hU hD i j hf hq
  have huR := DoubleNull.contDiffOn_partialU (n := 2) hr hD
  have hvR := DoubleNull.contDiffOn_partialV (n := 2) hr hD
  have huφ := DoubleNull.contDiffOn_partialU (n := 1) hφ hD
  have hvφ := DoubleNull.contDiffOn_partialV (n := 1) hφ hD
  have hrC := hr.continuousOn
  have hrden : ∀ q ∈ D, 2 * r q ≠ 0 := fun q hq => mul_ne_zero two_ne_zero (hrpos q hq).ne'
  have hrroot : ∀ q ∈ D, Real.sqrt (r q) ≠ 0 := fun q hq =>
    (Real.sqrt_pos.mpr (hrpos q hq)).ne'
  have hM : ContDiffOn ℝ 1 M D :=
    (((huR.of_le (by norm_num)).mul hvφ).add ((hvR.of_le (by norm_num)).mul huφ)).neg.div
      (contDiffOn_const.mul (hr.of_le (by norm_num))) hrden
  have hMeq : EqOn (U (V φ)) M A := by
    intro q hq
    have hs : U (V φ) q = u (v φ) q := by simpa using hjet 1 1 (by simpa using hφ) hq
    rw [hs]
    apply (eq_div_iff (hrden q (hAD hq))).mpr
    linear_combination (heq q (hAD hq)).1
  have huMeq (q) (hq : q ∈ A) : U (U (V φ)) q = u M q := by
    have hs : U M q = u M q := by simpa using hjet 1 0 hM hq
    exact (partialU_congr hMeq hq).trans hs
  have hDuM := (DoubleNull.contDiffOn_partialU (n := 0) hM hD).continuousOn
  have hu₂R := DoubleNull.contDiffOn_partialU (n := 1) huR hD
  have huvR := DoubleNull.contDiffOn_partialU (n := 1) hvR hD
  have hu₃R := (DoubleNull.contDiffOn_partialU (n := 0) hu₂R hD).continuousOn
  have hu₂vR := (DoubleNull.contDiffOn_partialU (n := 0) huvR hD).continuousOn
  have hu₂φ := (DoubleNull.contDiffOn_partialU (n := 0) huφ hD).continuousOn
  have hu₂Ω := (DoubleNull.contDiffOn_partialU (n := 0)
    (DoubleNull.contDiffOn_partialU (n := 1) hΩ hD) hD).continuousOn
  have hwave : ∀ p ∈ A, 2 * r p * U (V φ) p + U r p * V φ p + V r p * U φ p = 0 := by
    intro p hp
    dsimp only [U, V]
    linarith only [(hside.2.2.2.2.2.2 p hp).1]
  have hF : ContinuousOn F D := by
    dsimp only [F]
    refine ContinuousOn.div ?_ (continuousOn_const.mul hrC.sqrt)
      (fun q hq => mul_ne_zero two_ne_zero (hrroot q hq))
    exact (((((continuousOn_const.mul hu₂R.continuousOn).mul hM.continuousOn).sub
      ((continuousOn_const.mul huR.continuousOn).mul hDuM)).sub
      (hu₃R.mul hvφ.continuousOn)).sub (hu₂vR.mul huφ.continuousOn)).sub
      ((continuousOn_const.mul huvR.continuousOn).mul hu₂φ)
  have hH : ContinuousOn H D :=
    (((continuousOn_const.mul hu₂φ).mul hM.continuousOn).sub
      (huφ.continuousOn.mul hDuM)).add (continuousOn_const.mul hu₂Ω)
  have hEq (q : ℝ × ℝ) (hq : q ∈ A) :
      2 * r q * U (U (U (V φ))) q + V r q * X q = 2 * Real.sqrt (r q) * F q := by
    have h := RiEps.scalarWave_thirdU_equation hU hAcl
      (hside.2.2.2.1.of_le (by norm_num)) hside.2.2.2.2.1 hwave hq (hPosA q hq).ne'
    have h₁ : U (U r) q = u (u r) q := by simpa using hjet 2 0 (hr.of_le (by norm_num)) hq
    have h₂ : U r q = u r q := by simpa using hjet 1 0 (hr.of_le (by norm_num)) hq
    have h₃ : U (U (U r)) q = u (u (u r)) q := by simpa using hjet 3 0 (by simpa using hr) hq
    have h₄ : V φ q = v φ q := by simpa using hjet 0 1 (hφ.of_le (by norm_num)) hq
    have h₅ : U (U (V r)) q = u (u (v r)) q := by simpa using hjet 2 1 (by simpa using hr) hq
    have h₆ : U φ q = u φ q := by simpa using hjet 1 0 (hφ.of_le (by norm_num)) hq
    have h₇ : U (V r) q = u (v r) q := by simpa using hjet 1 1 (hr.of_le (by norm_num)) hq
    have h₈ : U (U φ) q = u (u φ) q := by simpa using hjet 2 0 (by simpa using hφ) hq
    change _ + _ = -4 * U (U r) q * U (V φ) q - 5 * U r q * U (U (V φ)) q -
      U (U (U r)) q * V φ q - U (U (V r)) q * U φ q - 2 * U (V r) q * U (U φ) q at h
    rw [h₁, hMeq hq, h₂, huMeq q hq, h₃, h₄, h₅, h₆, h₇, h₈] at h
    simpa only [F, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (hrroot q (hAD hq)))] using h
  have hWderiv (q : ℝ × ℝ) (hq : q ∈ S) :
      HasDerivAt (fun t => W (q.1,t)) (F q) q.2 := by
    have hqA := hAS hq
    have hqI := hInt hq
    have hrr : ContDiffOn ℝ 3 r A := hside.2.2.2.1.of_le (by norm_num)
    have hR' := RiEps.interior_partialV_slice (hrr.differentiableOn (by norm_num) q hqA) hqI
    have hX' := RiEps.scalarWave_thirdU_slice hU hAcl hrr hside.2.2.2.2.1 hwave
      (fun p hp => (hPosA p (interior_subset hp)).ne') hqI
    have hEq' := hEq q hqA
    have hId : V r q / (2 * Real.sqrt (r q)) * X q +
        Real.sqrt (r q) * U (U (U (V φ))) q = F q := by
      field_simp [hrroot q (hAD hqA)]
      rw [Real.sq_sqrt (hPosA q hqA).le]
      linarith only [hEq']
    exact hId ▸ (hR'.sqrt (hPosA q hqA).ne').mul hX'
  have hWcont : ContinuousOn W A := hside.2.2.2.1.continuousOn.sqrt.mul
    (GGGou2.contDiffOn_iterate_partialU hU 3 0 (by simpa using hside.2.2.2.2.1)).continuousOn
  have hBound {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f D) :
      ∃ C ≥ 0, ∀ q ∈ R, |f q| ≤ C := by
    obtain ⟨C,hC⟩ := hR.exists_bound_of_continuousOn (hf.mono hrect)
    exact ⟨max C 0, le_max_right _ _, fun q hq =>
      (by simpa only [Real.norm_eq_abs] using hC q hq : |f q| ≤ C).trans (le_max_left _ _)⟩
  obtain ⟨CF,hCF,hBF⟩ := hBound hF
  obtain ⟨CI,hCI,hBI⟩ := hBound (hrC.sqrt.inv₀ hrroot)
  have hseed : ContinuousOn (fun s : ℝ => W (s,w)) (Icc a b) :=
    hWcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => hAside ⟨hs,hw⟩)
  obtain ⟨CW,hBW⟩ := isCompact_Icc.exists_bound_of_continuousOn hseed
  let CX := (max CW 0 + CF * (h - l)) * CI
  have hlh : 0 ≤ h - l := sub_nonneg.mpr ((hJsub hw).1.trans (hJsub hw).2)
  have hCX : 0 ≤ CX := by dsimp only [CX]; positivity
  have hBX (q : ℝ × ℝ) (hq : q ∈ S) : |X q| ≤ CX := by
    have hslope (t : ℝ) (ht : t ∈ J) : ‖F (q.1,t)‖ ≤ CF := by
      rw [Real.norm_eq_abs]
      exact hBF _ (hAR (show (q.1,t) ∈ S from ⟨hq.1,ht⟩))
    have hdist := hJc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => W (q.1,t))
      (fun t ht => (hWderiv (q.1,t) ⟨hq.1,ht⟩).hasDerivWithinAt) hslope hw hq.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdist
    have hwidth : |q.2 - w| ≤ h - l :=
      abs_le.mpr ⟨by linarith [(hJsub hq.2).1, (hJsub hw).2],
        by linarith [(hJsub hq.2).2, (hJsub hw).1]⟩
    have hseed' : |W (q.1,w)| ≤ CW := by
      simpa only [Real.norm_eq_abs] using hBW q.1 (Ioo_subset_Icc_self hq.1)
    have hWb : |W q| ≤ max CW 0 + CF * (h - l) := by
      calc
        |W q| ≤ |W (q.1,w)| + |W q - W (q.1,w)| := by
          have h := abs_add_le (W q - W (q.1,w)) (W (q.1,w))
          rw [sub_add_cancel, add_comm] at h
          exact h
        _ ≤ max CW 0 + CF * (h - l) := add_le_add (hseed'.trans (le_max_left _ _))
          (hdist.trans (mul_le_mul_of_nonneg_left hwidth hCF))
    have hXq : X q = W q * (Real.sqrt (r q))⁻¹ := by
      dsimp only [W]
      field_simp [hrroot q (hrect (hAR hq))]
    rw [hXq, abs_mul]
    exact mul_le_mul hWb (hBI q (hAR hq)) (abs_nonneg _) (by positivity)
  let P := fun q => F q / Real.sqrt (r q)
  let Q := fun q => v r q / (2 * r q)
  obtain ⟨CP,hCP,hBP⟩ := hBound (hF.div hrC.sqrt hrroot : ContinuousOn P D)
  obtain ⟨CQ,hCQ,hBQ⟩ := hBound
    (hvR.continuousOn.div (continuousOn_const.mul hrC) hrden : ContinuousOn Q D)
  obtain ⟨CH,hCH,hBH⟩ := hBound hH
  obtain ⟨CV,hCV,hBV⟩ := hBound hvφ.continuousOn
  refine ⟨⟨max (CP + CQ * CX) (CV * CX + CH), by positivity⟩, fun q hq => ?_⟩
  have hqR := hAR hq
  have hqA := hAS hq
  have hrv : V r q = v r q := by simpa using hjet 0 1 (hr.of_le (by norm_num)) hqA
  have hφv : V φ q = v φ q := by simpa using hjet 0 1 (hφ.of_le (by norm_num)) hqA
  have hScalar : U (U (U (V φ))) q = P q - Q q * X q := by
    have hs := hEq q hqA
    rw [hrv] at hs
    dsimp only [P, Q]
    field_simp [hrroot q (hAD hqA), (hPosA q hqA).ne']
    nlinarith only [congrArg (fun x : ℝ => x * Real.sqrt (r q)) hs,
      congrArg (fun x : ℝ => 2 * F q * x) (Real.sq_sqrt (hPosA q hqA).le)]
  have hLapse : U (U (U (V L))) q = -v φ q * X q + H q := by
    have hs := RiEps.lapse_thirdU_equation hside hqA
    have huφ₁ : U φ q = u φ q := by simpa using hjet 1 0 (hφ.of_le (by norm_num)) hqA
    have huφ₂ : U (U φ) q = u (u φ) q := by simpa using hjet 2 0 (by simpa using hφ) hqA
    have huΩ₂ : U (U Ω) q = u (u Ω) q := by simpa using hjet 2 0 (by simpa using hΩ) hqA
    change U (U (U (V L))) q = -X q * V φ q - 2 * U (U φ) q * U (V φ) q -
      U φ q * U (U (V φ)) q + Λ / 2 * U (U Ω) q at hs
    rw [hφv, huφ₂, hMeq hqA, huφ₁, huMeq q hqA, huΩ₂] at hs
    dsimp only [H]
    linarith only [hs, mul_comm (X q) (v φ q)]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  change |U (U (U (V φ))) q| ≤ _ ∧ |U (U (U (V L))) q| ≤ _
  rw [hScalar, hLapse]
  refine ⟨(abs_sub _ _).trans ?_, (abs_add_le _ _).trans ?_⟩
  · rw [abs_mul]
    exact (add_le_add (hBP q hqR) (mul_le_mul (hBQ q hqR) (hBX q hq) (abs_nonneg _) hCQ)).trans
      (le_max_left _ _)
  · rw [abs_mul, abs_neg]
    exact (add_le_add (mul_le_mul (hBV q hqR) (hBX q hq) (abs_nonneg _) hCV) (hBH q hqR)).trans
      (le_max_right _ _)

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, closed incoming seam segment).
On a compact positive-radius seam rectangle, the common C² solution and
its classical side restrictions give matching pure incoming cubic traces
of the scalar and log lapse, also at the ends of the incoming interval. -/
theorem seamC3S1_scalarLapseIncomingOnClosedSegment
    {D S T : Set (ℝ × ℝ)} {a b l v₀ h Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hl : l < v₀) (hh : v₀ < h)
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q)
    (hside : ∀ A : Set (ℝ × ℝ), A = S ∨ A = T →
      A ⊆ D ∧ A ⊆ closure (interior A) ∧ IsDoubleNullSolution 3 Λ A Ω r φ)
    (hrect : Icc a b ×ˢ Icc l h ⊆ D)
    (hrectS : Icc a b ×ˢ Ioo l v₀ ⊆ S) (hrectT : Icc a b ×ˢ Ioo v₀ h ⊆ T) :
    let L := fun q => Real.log (Ω q)
    ∀ f ∈ ({φ,L} : Set ((ℝ × ℝ) → ℝ)),
      ∃ G : ℝ → ℝ, ContinuousOn G (Icc a b) ∧ ∀ u ∈ Icc a b,
        Tendsto ((partialU S)^[3] f) (𝓝[Icc a b ×ˢ Ioo l v₀] (u,v₀)) (𝓝 (G u)) ∧
        Tendsto ((partialU T)^[3] f) (𝓝[Icc a b ×ˢ Ioo v₀ h] (u,v₀)) (𝓝 (G u)) := by
  intro L
  have hJ₁ : Ioo l v₀ ⊆ Icc l h := fun _ hp => ⟨hp.1.le, (hp.2.trans hh).le⟩
  have hJ₂ : Ioo v₀ h ⊆ Icc l h := fun _ hp => ⟨(hl.trans hp.1).le, hp.2.le⟩
  obtain ⟨hSD,hScl,hS⟩ := hside S (Or.inl rfl)
  obtain ⟨hTD,hTcl,hT⟩ := hside T (Or.inr rfl)
  obtain ⟨K₁,hK₁⟩ := seamC3S1_incomingNormalBoundsOnRectangle
    hcommon hrpos hS hSD hScl isOpen_Ioo (convex_Ioo _ _)
    (show (l + v₀) / 2 ∈ Ioo l v₀ from ⟨by linarith, by linarith⟩) hJ₁ hrect hrectS
  obtain ⟨K₂,hK₂⟩ := seamC3S1_incomingNormalBoundsOnRectangle
    hcommon hrpos hT hTD hTcl isOpen_Ioo (convex_Ioo _ _)
    (show (v₀ + h) / 2 ∈ Ioo v₀ h from ⟨by linarith, by linarith⟩) hJ₂ hrect hrectT
  have hline : MapsTo (fun u => (u,v₀)) (Icc a b) D :=
    fun u hu => hrect ⟨hu,hl.le,hh.le⟩
  have hlcl : v₀ ∈ closure (Ioo l v₀) := by rw [closure_Ioo hl.ne]; exact ⟨hl.le,le_rfl⟩
  have hhcl : v₀ ∈ closure (Ioo v₀ h) := by rw [closure_Ioo hh.ne]; exact ⟨le_rfl,hh.le⟩
  have hφ (A : Set (ℝ × ℝ)) (hA : A = S ∨ A = T) :
      A ⊆ D ∧ UniqueDiffOn ℝ A ∧ A ⊆ closure (interior A) ∧ ContDiffOn ℝ 3 φ A ∧
        ContDiffOn ℝ 2 (partialU A (partialV A φ)) A := by
    obtain ⟨hAD,hAcl,hAs⟩ := hside A hA
    refine ⟨hAD,hAs.2.1,hAcl,hAs.2.2.2.2.1, fun q hq => ?_⟩
    apply RiEps.scalarMixed_contDiffWithinAt hAs.2.1 (hAs.2.2.2.1.of_le (by norm_num))
      hAs.2.2.2.2.1 _ hq (hrpos q (hAD hq)).ne'
    intro p hp
    linarith only [(hAs.2.2.2.2.2.2 p hp).1]
  have hL (A : Set (ℝ × ℝ)) (hA : A = S ∨ A = T) :
      A ⊆ D ∧ UniqueDiffOn ℝ A ∧ A ⊆ closure (interior A) ∧ ContDiffOn ℝ 3 L A ∧
        ContDiffOn ℝ 2 (partialU A (partialV A L)) A := by
    obtain ⟨hAD,hAcl,hAs⟩ := hside A hA
    exact ⟨hAD,hAs.2.1,hAcl, hAs.2.2.1.log (fun q hq => (hAs.2.2.2.2.2.1 q hq).ne'),
      RiEps.lapseMixed_contDiffOn hAs⟩
  intro f hf
  rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hf : f = φ ∨ f = L) with rfl | rfl
  · exact seamC3S1_closedIncomingField hab hcommon.2.1 hcommon.2.2.2.2.1 hline
      isOpen_Ioo isOpen_Ioo (convex_Ioo _ _) (convex_Ioo _ _) hlcl hhcl hφ hrectS hrectT
      ⟨K₁, fun q hq => (hK₁ q hq).1⟩ ⟨K₂, fun q hq => (hK₂ q hq).1⟩
  · exact seamC3S1_closedIncomingField hab hcommon.2.1
      (hcommon.2.2.1.log fun q hq => (hcommon.2.2.2.2.2.1 q hq).ne') hline
      isOpen_Ioo isOpen_Ioo (convex_Ioo _ _) (convex_Ioo _ _) hlcl hhcl hL hrectS hrectT
      ⟨K₁, fun q hq => (hK₁ q hq).2⟩ ⟨K₂, fun q hq => (hK₂ q hq).2⟩

end CriticalCollapse.NonColl
