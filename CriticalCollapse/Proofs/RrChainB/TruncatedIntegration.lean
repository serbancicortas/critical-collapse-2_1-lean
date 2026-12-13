module

public import CriticalCollapse.Proofs.RrChainB.DeltaTriangle

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
Fubini on the exact truncated characteristic triangle, with both source
slice descriptions. Continuity is needed only on that closed triangle. -/
theorem rr63C_truncatedSwap {u v uE : ℝ} (huv : u ≤ v) (huE : u ≤ uE)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (deltaTriangle uE (u,v))) :
    (∫ s in u..min v uE, ∫ t in s..v, f (s,t)) =
      ∫ t in u..v, ∫ s in u..min t uE, f (s,t) := by
  let T := deltaTriangle uE (u,v)
  let F : C(T,ℝ) := ⟨fun q => f q,hf.domRestrict⟩
  obtain ⟨H,hH⟩ := F.exists_restrict_eq (rr63Dc2I2_triangleCompact uE (u,v)).isClosed
  have heq : ∀ q ∈ T, H q = f q := by
    intro q hq
    exact congrArg (fun G : C(T,ℝ) => G ⟨q,hq⟩) hH
  let b := min v uE
  have hub : u ≤ b := le_min huv huE
  have hb : b ≤ v := min_le_left _ _
  let g : ℝ × ℝ → ℝ := fun q => H (q.1+u,q.2+u)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hi := Gt18p.past_integral_swap (sub_nonneg.mpr hub)
    (show b-u ≤ v-u by linarith) hg.continuousOn
  have hl : (∫ s in (0:ℝ)..b-u, ∫ t in s..v-u, g (s,t)) =
      ∫ s in u..b, ∫ t in s..v, H (s,t) := by
    calc
      _ = ∫ s in (0:ℝ)..b-u, ∫ t in s+u..v, H (s+u,t) := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only [g]
        simpa only [sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (fun t => H (s+u,t)) u
            (a := s) (b := v-u))
      _ = _ := by
        simpa only [zero_add,sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (fun s => ∫ t in s..v, H (s,t)) u
            (a := 0) (b := b-u))
  have hr : (∫ t in (0:ℝ)..v-u, ∫ s in 0..min (b-u) t, g (s,t)) =
      ∫ t in u..v, ∫ s in u..min t uE, H (s,t) := by
    calc
      _ = ∫ t in (0:ℝ)..v-u, ∫ s in u..min b (t+u), H (s,t+u) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only [g]
        have hm : min (b-u) t+u = min b (t+u) := by
          rw [← min_add_add_right,sub_add_cancel]
        simpa only [zero_add,hm] using
          (intervalIntegral.integral_comp_add_right (fun s => H (s,t+u)) u
            (a := 0) (b := min (b-u) t))
      _ = ∫ t in u..v, ∫ s in u..min b t, H (s,t) := by
        simpa only [zero_add,sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (fun t => ∫ s in u..min b t, H (s,t)) u
            (a := 0) (b := v-u))
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le huv] at ht
        dsimp only
        congr 1
        dsimp only [b]
        rw [min_comm v uE,min_assoc,min_eq_right ht.2,min_comm]
  rw [hl,hr] at hi
  calc
    _ = ∫ s in u..b, ∫ t in s..v, H (s,t) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hub] at hs
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (hs.2.trans hb)] at ht
      exact (heq (s,t) ⟨hs.1,hs.2.trans (min_le_right _ _),ht.1,ht.2⟩).symm
    _ = _ := hi
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le huv] at ht
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (le_min ht.1 huE)] at hs
      exact heq (s,t) ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),ht.2⟩

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
continuity on the truncated triangle supplies integrability in the outgoing
slice description, without extending the physical source solution. -/
theorem rr63C_truncatedIntegrable {u v uE : ℝ} (huv : u ≤ v) (huE : u ≤ uE)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (deltaTriangle uE (u,v))) :
    IntervalIntegrable (fun s => ∫ t in s..v, f (s,t)) volume u (min v uE) := by
  let T := deltaTriangle uE (u,v)
  let F : C(T,ℝ) := ⟨fun q => f q,hf.domRestrict⟩
  obtain ⟨H,hH⟩ := F.exists_restrict_eq (rr63Dc2I2_triangleCompact uE (u,v)).isClosed
  have heq : ∀ q ∈ T, H q = f q := by
    intro q hq
    exact congrArg (fun G : C(T,ℝ) => G ⟨q,hq⟩) hH
  have hi := (LocRi191.riaIe_inner_integrable huv H.continuous.continuousOn).mono_set
    (show uIcc u (min v uE) ⊆ uIcc u v by
      rw [uIcc_of_le (le_min huv huE),uIcc_of_le huv]
      exact Icc_subset_Icc le_rfl (min_le_left _ _))
  apply hi.congr
  intro s hs
  rw [uIoc_of_le (le_min huv huE)] at hs
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (hs.2.trans (min_le_left _ _))] at ht
  exact heq (s,t) ⟨hs.1.le,hs.2.trans (min_le_right _ _),ht.1,ht.2⟩

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
the outgoing divergence integrates to the top flux, with zero centre data. -/
theorem rr63C_truncatedPartialV {D : Set (ℝ × ℝ)} {u v uE : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (huv : u ≤ v) (huE : u ≤ uE) (hsub : deltaTriangle uE (u,v) ⊆ D)
    (hc : ∀ s ∈ Icc u (min v uE), f (s,s) = 0) :
    (∫ s in u..min v uE, ∫ t in s..v, partialV D f (s,t)) =
      ∫ s in u..min v uE, f (s,v) := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (le_min huv huE)] at hs
  have hmaps : MapsTo (fun t : ℝ => (s,t)) (Icc s v) D := fun _ ht =>
    hsub ⟨hs.1,hs.2.trans (min_le_right _ _),ht.1,ht.2⟩
  dsimp only
  rw [Gt18p.integral_partialV (hs.2.trans (min_le_left _ _)) hD hf hmaps,
    hc s hs,sub_zero]

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
the incoming divergence integrates to minus the left flux; both the
centre edge and the truncated outgoing edge are accounted for. -/
theorem rr63C_truncatedPartialU {D : Set (ℝ × ℝ)} {u v uE : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (huv : u ≤ v) (huE : u ≤ uE) (hsub : deltaTriangle uE (u,v) ⊆ D)
    (hc : ∀ s ∈ Icc u (min v uE), f (s,s) = 0)
    (hcone : ∀ t ∈ Icc uE v, f (uE,t) = 0) :
    (∫ s in u..min v uE, ∫ t in s..v, partialU D f (s,t)) =
      -(∫ t in u..v, f (u,t)) := by
  rw [rr63C_truncatedSwap huv huE
    ((contDiffOn_partialU (n := 0) hf hD).continuousOn.mono hsub),
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le huv] at ht
  have hmaps : MapsTo (fun s : ℝ => (s,t)) (Icc u (min t uE)) D := fun _ hs =>
    hsub ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),ht.2⟩
  dsimp only
  rw [Gt18p.integral_partialU (le_min ht.1 huE) hD hf hmaps]
  have hz : f (min t uE,t) = 0 := by
    by_cases hle : t ≤ uE
    · rw [min_eq_left hle]
      exact hc t ⟨ht.1,le_min ht.2 hle⟩
    · rw [min_eq_right (not_le.mp hle).le]
      exact hcone t ⟨(not_le.mp hle).le,ht.2⟩
  rw [hz,zero_sub]

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
linearity on the actual truncated triangle has no extra integrability
premise; compact source continuity discharges it. -/
theorem rr63C_truncatedIntegralSub {u v uE : ℝ} (huv : u ≤ v) (huE : u ≤ uE)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (deltaTriangle uE (u,v)))
    (hg : ContinuousOn g (deltaTriangle uE (u,v))) :
    (∫ s in u..min v uE, ∫ t in s..v, (f (s,t)-g (s,t))) =
      (∫ s in u..min v uE, ∫ t in s..v, f (s,t))-
        ∫ s in u..min v uE, ∫ t in s..v, g (s,t) := by
  calc
    _ = ∫ s in u..min v uE,
        ((∫ t in s..v, f (s,t))-(∫ t in s..v, g (s,t))) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (le_min huv huE)] at hs
      have hm : MapsTo (fun t : ℝ => (s,t)) (Icc s v) (deltaTriangle uE (u,v)) :=
        fun _ ht => ⟨hs.1,hs.2.trans (min_le_right _ _),ht.1,ht.2⟩
      exact intervalIntegral.integral_sub
        ((hf.comp (by fun_prop) hm).intervalIntegrable_of_Icc (hs.2.trans (min_le_left _ _)))
        ((hg.comp (by fun_prop) hm).intervalIntegrable_of_Icc (hs.2.trans (min_le_left _ _)))
    _ = _ := intervalIntegral.integral_sub (rr63C_truncatedIntegrable huv huE hf)
      (rr63C_truncatedIntegrable huv huE hg)

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
the exact two-flux energy divergence identity on Delta(u,v). Both zero
boundaries are retained and all derivatives are within the source domain. -/
theorem rr63C_truncatedEnergyDivergence {D : Set (ℝ × ℝ)} {u v uE : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (huv : u ≤ v) (huE : u ≤ uE) (hsub : deltaTriangle uE (u,v) ⊆ D)
    (hc : ∀ s ∈ Icc u (min v uE),
      partialU D f (s,s) = 0 ∧ partialV D f (s,s) = 0)
    (hcone : ∀ t ∈ Icc uE v, partialV D f (uE,t) = 0) :
    deltaEnergy D f uE (u,v) =
      ∫ s in u..min v uE, ∫ t in s..v,
        (partialV D (fun q => (partialU D f q)^2) (s,t)-
          partialU D (fun q => (partialV D f q)^2) (s,t)) := by
  have hA : ContDiffOn ℝ 1 (fun q => (partialU D f q)^2) D :=
    (contDiffOn_partialU (n := 1) hf hD).pow 2
  have hB : ContDiffOn ℝ 1 (fun q => (partialV D f q)^2) D :=
    (contDiffOn_partialV (n := 1) hf hD).pow 2
  rw [rr63C_truncatedIntegralSub huv huE
      ((contDiffOn_partialV (n := 0) hA hD).continuousOn.mono hsub)
      ((contDiffOn_partialU (n := 0) hB hD).continuousOn.mono hsub),
    rr63C_truncatedPartialV hD hA huv huE hsub
      (fun s hs => by rw [(hc s hs).1]; norm_num),
    rr63C_truncatedPartialU hD hB huv huE hsub
      (fun s hs => by rw [(hc s hs).2]; norm_num)
      (fun t ht => by rw [hcone t ht]; norm_num)]
  unfold deltaEnergy
  ring

end CriticalCollapse.RrChainB
