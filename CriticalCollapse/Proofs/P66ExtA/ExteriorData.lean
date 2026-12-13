module

public import CriticalCollapse.Proofs.C3xCont212.RectangleData
public import CriticalCollapse.Proofs.P66ExtA.ConeRay

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP §1.3, B-data): the ingoing Ray constraint is inherited
from the actual frozen strip solution and its closed boundary trace. -/
theorem ingoingRay_of_strip {a b lo Λ : ℝ} (hab : a < b) (hlo : lo < 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc lo 0) Ω r φ) :
    ∀ u ∈ Icc a b,
      iteratedDerivWithin 2 (fun u => r (u,0)) (Icc a b) u =
        derivWithin (fun u => Real.log (Ω (u,0))) (Icc a b) u *
          derivWithin (fun u => r (u,0)) (Icc a b) u -
            r (u,0)*(derivWithin (fun u => φ (u,0)) (Icc a b) u)^2 := by
  let Q := Icc a b ×ˢ Icc lo 0
  have hI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have h0 : (0 : ℝ) ∈ Icc lo 0 := ⟨hlo.le,le_rfl⟩
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) Q :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have jet1 {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f Q)
      (u : ℝ) (hu : u ∈ Icc a b) :
      derivWithin (fun u => f (u,0)) (Icc a b) u = partialU Q f (u,0) := by
    simpa only [iteratedDerivWithin_one, Function.iterate_one] using
      (GGGou2.iterate_partialU_edge hI hsol.2.1 h0 1 hf u hu).symm
  intro u hu
  have hp : (u,0) ∈ Q := ⟨hu,h0⟩
  rw [jet1 (hω.of_le (by norm_num)) u hu,
    jet1 (hsol.2.2.2.1.of_le (by norm_num)) u hu,
    jet1 (hsol.2.2.2.2.1.of_le (by norm_num)) u hu,
    ← GGGou2.iterate_partialU_edge hI hsol.2.1 h0 2
      (hsol.2.2.2.1.of_le (by norm_num)) u hu]
  have heq := hsol.2.2.2.2.2.2 (u,0) hp
  have hc := (BPIds2.gt04_constraints_of_ray hsol.2.1
    (hsol.2.2.2.1.of_le (by norm_num)) (hsol.2.2.1.of_le (by norm_num)) hp
    (hsol.2.2.2.2.2.1 _ hp) heq.2.2.2.1 heq.2.2.2.2).1
  unfold GT03.constraintU at hc
  simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
    (show partialU Q (partialU Q r) (u,0) =
      partialU Q (fun p => Real.log (Ω p)) (u,0)*partialU Q r (u,0)-
        r (u,0)*(partialU Q φ (u,0))^2 by linarith [hc])

/-- Graph node P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP §1.3 L0/B; P66-CLOSE §4): assemble the actual strip
trace and TRANS outgoing datum into the landed constrained rectangle-data
carrier, at k=2 or k=3. Positivity on the entire outgoing edge is proved
from its positive slope and CORNER value. No local solution is assumed. -/
theorem exteriorRectangle_data {a b lo W Λ : ℝ} {k : ℕ}
    (hab : a < b) (hlo : lo < 0) (hW : 0 < W) (hk : 2 ≤ k) (hk3 : k ≤ 3)
    {Ω r φ : ℝ × ℝ → ℝ} {rL ωL φL : ℝ → ℝ}
    (hSTRIP2G : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc lo 0) Ω r φ)
    (hP66B : ∀ u ∈ Icc a b, 0 < r (u,0))
    (hTRANS : ContDiffOn ℝ 3 φL (Icc 0 W) ∧ ContDiffOn ℝ 3 ωL (Icc 0 W) ∧
      ContDiffOn ℝ 4 rL (Icc 0 W) ∧
      ∀ w ∈ Icc 0 W,
        0 < derivWithin rL (Icc 0 W) w ∧
        iteratedDerivWithin 2 rL (Icc 0 W) w =
          derivWithin ωL (Icc 0 W) w*derivWithin rL (Icc 0 W) w-
            rL w*(derivWithin φL (Icc 0 W) w)^2)
    (hP66Corner : r (b,0) = rL 0 ∧ Real.log (Ω (b,0)) = ωL 0 ∧ φ (b,0) = φL 0) :
    C3xCont212.RectangleData k a b 0 W
      (fun u => (r (u,0), Real.log (Ω (u,0)), φ (u,0)))
      (fun w => (rL w,ωL w,φL w)) := by
  let Q := Icc a b ×ˢ Icc lo 0
  have h0 : (0 : ℝ) ∈ Icc lo 0 := ⟨hlo.le,le_rfl⟩
  have slice {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f Q) :
      ContDiffOn ℝ j (fun u => f (u,0)) (Icc a b) :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hu => ⟨hu,h0⟩)
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) Q :=
    hSTRIP2G.2.2.1.log (fun p hp => (hSTRIP2G.2.2.2.2.2.1 p hp).ne')
  obtain ⟨hφL,hωL,hrL,hRay⟩ := hTRANS
  have hB3 : ContDiffOn ℝ 3
      (fun u => (r (u,0), Real.log (Ω (u,0)), φ (u,0))) (Icc a b) :=
    (slice (hSTRIP2G.2.2.2.1.of_le (by norm_num))).prodMk
      ((slice hω).prodMk (slice hSTRIP2G.2.2.2.2.1))
  have hL3 : ContDiffOn ℝ 3 (fun w => (rL w,ωL w,φL w)) (Icc 0 W) :=
    (hrL.of_le (by norm_num)).prodMk (hωL.prodMk hφL)
  have hrB4 := slice hSTRIP2G.2.2.2.1
  have hRayB := ingoingRay_of_strip hab hlo hSTRIP2G
  have hMono : MonotoneOn rL (Icc 0 W) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 W) hrL.continuousOn
    · exact (hrL.differentiableOn (by norm_num)).mono interior_subset
    intro w hw
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hw)]
    exact (hRay w (interior_subset hw)).1.le
  refine ⟨hab,hW,hk,hB3.of_le (by exact_mod_cast hk3),
    hL3.of_le (by exact_mod_cast hk3),hrB4.of_le (by exact_mod_cast (show k+1 ≤ 4 by omega)),
    hrL.of_le (by exact_mod_cast (show k+1 ≤ 4 by omega)),?_,?_,?_,hP66B,?_⟩
  · intro u hu
    dsimp only [GtCore148.edgeRay]
    rw [hRayB u hu]
    ring
  · intro w hw
    dsimp only [GtCore148.edgeRay]
    rw [(hRay w hw).2]
    ring
  · exact Prod.ext hP66Corner.1 (Prod.ext hP66Corner.2.1 hP66Corner.2.2)
  · intro w hw
    have hp : 0 < rL 0 := hP66Corner.1 ▸ hP66B b (right_mem_Icc.mpr hab.le)
    exact hp.trans_le (hMono ⟨le_rfl,hW.le⟩ hw hw.1)

end CriticalCollapse.P66ExtA
