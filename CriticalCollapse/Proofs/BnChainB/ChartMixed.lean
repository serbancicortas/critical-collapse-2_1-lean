module

public import CriticalCollapse.Proofs.BnChainB.Chart
public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph node BNCD-CH, commutation with the unchanged outgoing
coordinate (BNCD-CLOSE §3.5). Uses the frozen within-product partial. -/
theorem bncdCH_partialU {I s t : Set ℝ} {x : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hs : UniqueDiffOn ℝ s)
    (hx : ContDiffOn ℝ 1 x s) (hf : ContDiffOn ℝ 1 f (I ×ˢ t))
    (hm : MapsTo x s t) {u z : ℝ} (hu : u ∈ I) (hz : z ∈ s) :
    partialU (I ×ˢ s) (fun p => f (p.1,x p.2)) (u,z) =
      partialU (I ×ˢ t) f (u,x z) := by
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1,x p.2)) (I ×ˢ s) (I ×ˢ t) :=
    fun p hp => ⟨hp.1,hm hp.2⟩
  have hc := DoubleNull.partial_comp_reparam
    (a := fun y : ℝ => y) (b := x) ((hI.prod hs) (u,z) ⟨hu,hz⟩)
    (fun p hp => hp.1) (fun p hp => hp.2) hmap
    (hasDerivWithinAt_id u I)
    ((hx.differentiableOn (by norm_num) z hz).hasDerivWithinAt)
    (hf.differentiableOn (by norm_num) _ ⟨hu,hm hz⟩)
  simpa only [one_mul] using hc.1

/-- Graph node BNCD-CH, mixed one-sided chain rules through total
order three (BNCD-CLOSE §3.5). The source scalar is C3, so its outgoing
partial is C2; no fourth scalar derivative is assumed. -/
theorem bncdCH_mixed_rules {I s t : Set ℝ} {x : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 2 x s) (hf : ContDiffOn ℝ 3 f (I ×ˢ t))
    (hm : MapsTo x s t) {u z : ℝ} (hu : u ∈ I) (hz : z ∈ s) :
    let F := fun p : ℝ × ℝ => f (p.1,x p.2)
    let fu := fun y => partialU (I ×ˢ t) f (u,y)
    derivWithin (fun y => partialU (I ×ˢ s) F (u,y)) s z =
      derivWithin fu t (x z)*derivWithin x s z ∧
    iteratedDerivWithin 2 (fun y => partialU (I ×ˢ s) F (u,y)) s z =
      iteratedDerivWithin 2 fu t (x z)*(derivWithin x s z)^2+
        derivWithin fu t (x z)*iteratedDerivWithin 2 x s z := by
  intro F fu
  have hfu : ContDiffOn ℝ 2 fu t :=
    (Calc.contDiffOn_partialU (hI.prod ht) hf).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hu,hy⟩)
  have he : EqOn (fun y => partialU (I ×ˢ s) F (u,y)) (fu ∘ x) s := by
    intro y hy
    exact bncdCH_partialU hI hs (hx.of_le (by norm_num)) (hf.of_le (by norm_num)) hm hu hy
  refine ⟨?_,?_⟩
  · rw [derivWithin_congr he (he hz)]
    exact derivWithin_comp z (hfu.differentiableOn (by norm_num) _ (hm hz))
      (hx.differentiableOn (by norm_num) _ hz) hm
  · rw [iteratedDerivWithin_congr he hz]
    exact iteratedDerivWithin_comp_two (hfu _ (hm hz)) (hx _ hz) ht hs hz hm

/-- Graph node BNCD-CH, the lapse Jacobian is independent of u
(BNCD-CLOSE §3.5). The derivative vanishes on each closed chart side. -/
theorem bncdCH_partialU_ingoing {I s : Set ℝ} {g : ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hs : UniqueDiffOn ℝ s)
    (hg : ContDiffOn ℝ 1 g s) {u z : ℝ} (hu : u ∈ I) (hz : z ∈ s) :
    partialU (I ×ˢ s) (fun p : ℝ × ℝ => g p.2) (u,z) = 0 := by
  have hmap : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (I ×ˢ s) s := fun _ hp => hp.2
  have hc := (hg.differentiableOn (by norm_num) z hz).hasDerivWithinAt.comp_hasFDerivWithinAt
    (u,z) (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := (u,z))) hmap
  change partialU (I ×ˢ s) (g ∘ Prod.snd) (u,z) = 0
  rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hc ((hI.prod hs) _ ⟨hu,hz⟩)]
  simp

/-- Graph node BNCD-CH, the logarithmic lapse has the same outgoing
partial as the source lapse log composed with the chart. In particular,
there are no mixed-u derivatives of the logarithmic Jacobian term. -/
theorem bncdCH_partialU_corrected {I s t : Set ℝ} {x f : ℝ → ℝ}
    {ell : ℝ × ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hs : UniqueDiffOn ℝ s)
    (hx : ContDiffOn ℝ 1 x s) (hell : ContDiffOn ℝ 1 ell (I ×ˢ t))
    (hf : ContDiffOn ℝ 1 f s) (hm : MapsTo x s t)
    {u z : ℝ} (hu : u ∈ I) (hz : z ∈ s) :
    partialU (I ×ˢ s) (fun p => ell (p.1,x p.2)+f p.2) (u,z) =
      partialU (I ×ˢ t) ell (u,x z) := by
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ell (p.1,x p.2)) (I ×ˢ s) :=
    hell.comp (contDiffOn_fst.prodMk (hx.comp contDiffOn_snd (fun _ hp => hp.2)))
      (fun p hp => ⟨hp.1,hm hp.2⟩)
  have hfS : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.2) (I ×ˢ s) :=
    hf.comp contDiffOn_snd (fun _ hp => hp.2)
  rw [DoubleNull.partialU_add ((hI.prod hs) _ ⟨hu,hz⟩)
    (hF.differentiableOn (by norm_num) _ ⟨hu,hz⟩)
    (hfS.differentiableOn (by norm_num) _ ⟨hu,hz⟩),
    bncdCH_partialU_ingoing hI hs hf hu hz,
    bncdCH_partialU hI hs hx hell hm hu hz,add_zero]

/-- Graph node BNCD-CH, mixed quantitative estimate (BNCD-CLOSE §3.5).
The chart constant and source-jet bound are fixed before both functions;
C2 regularity suffices for the outgoing partial of a C3 source scalar. -/
theorem bncdCH_composition_bound_two (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {s t : Set ℝ} {x f : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 2 x s) (hf : ContDiffOn ℝ 2 f t)
    (hm : MapsTo x s t)
    (hxB : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ z ∈ s,
      |iteratedDerivWithin j x s z| ≤ K)
    (hfB : ∀ j : ℕ, j ≤ 2 → ∀ y ∈ t,
      |iteratedDerivWithin j f t y| ≤ M) :
    ∀ j : ℕ, j ≤ 2 → ∀ z ∈ s,
      |iteratedDerivWithin j (f ∘ x) s z| ≤ 3*M*(K+1)^2 := by
  intro j hj z hz
  have hf0 := hfB 0 (by omega) _ (hm hz)
  have hf1 := hfB 1 (by omega) _ (hm hz)
  have hf2 := hfB 2 (by omega) _ (hm hz)
  have hx1 := hxB 1 (by omega) (by omega) z hz
  have hx2 := hxB 2 (by omega) (by omega) z hz
  simp only [iteratedDerivWithin_zero,iteratedDerivWithin_one] at hf0 hf1 hx1
  have hpow : 1 ≤ (K+1)^2 := by nlinarith [sq_nonneg K]
  have hpowK : K ≤ (K+1)^2 := by nlinarith [sq_nonneg K]
  have hpowK2 : K^2 ≤ (K+1)^2 := by nlinarith
  interval_cases j
  · simpa only [iteratedDerivWithin_zero,comp_apply] using hf0.trans (by nlinarith)
  · simp only [iteratedDerivWithin_one]
    rw [derivWithin_comp z (hf.differentiableOn (by norm_num) _ (hm hz))
      (hx.differentiableOn (by norm_num) _ hz) hm,abs_mul]
    exact (mul_le_mul hf1 hx1 (abs_nonneg _) hM).trans (by nlinarith)
  · rw [iteratedDerivWithin_comp_two (hf _ (hm hz)) (hx _ hz) ht hs hz hm]
    calc
      _ ≤ |iteratedDerivWithin 2 f t (x z)*derivWithin x s z^2|+
        |derivWithin f t (x z)*iteratedDerivWithin 2 x s z| := abs_add_le _ _
      _ ≤ M*K^2+M*K := by
        simp only [abs_mul,abs_pow]
        gcongr
      _ ≤ 3*M*(K+1)^2 := by nlinarith

/-- Graph node BNCD-CH, mixed scalar estimate on the actual product
chart (BNCD-CLOSE §3.5). Constants depend only on the source mixed-jet
bound and chart bound, not on the outgoing slice or either endpoint. -/
theorem bncdCH_mixed_bound (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {I s t : Set ℝ} {x : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 2 x s) (hf : ContDiffOn ℝ 3 f (I ×ˢ t))
    (hm : MapsTo x s t)
    (hxB : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ z ∈ s,
      |iteratedDerivWithin j x s z| ≤ K)
    (hfB : ∀ u ∈ I, ∀ j : ℕ, j ≤ 2 → ∀ y ∈ t,
      |iteratedDerivWithin j (fun ξ => partialU (I ×ˢ t) f (u,ξ)) t y| ≤ M) :
    ∀ u ∈ I, ∀ j : ℕ, j ≤ 2 → ∀ z ∈ s,
      |iteratedDerivWithin j
        (fun ξ => partialU (I ×ˢ s) (fun p => f (p.1,x p.2)) (u,ξ)) s z| ≤
          3*M*(K+1)^2 := by
  intro u hu j hj z hz
  have hfu : ContDiffOn ℝ 2 (fun y => partialU (I ×ˢ t) f (u,y)) t :=
    (Calc.contDiffOn_partialU (hI.prod ht) hf).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hu,hy⟩)
  have he : EqOn (fun y => partialU (I ×ˢ s) (fun p => f (p.1,x p.2)) (u,y))
      ((fun y => partialU (I ×ˢ t) f (u,y)) ∘ x) s :=
    fun y hy => bncdCH_partialU hI hs (hx.of_le (by norm_num))
      (hf.of_le (by norm_num)) hm hu hy
  rw [iteratedDerivWithin_congr he hz]
  exact bncdCH_composition_bound_two K M hK hM hs ht hx hfu hm hxB (hfB u hu) j hj z hz

/-- Graph node BNCD-CH, mixed logarithmic-lapse estimate with its
actual Jacobian correction (BNCD-CLOSE §3.5). The ingoing-only
Jacobian has zero outgoing partial before any further xi differentiation. -/
theorem bncdCH_corrected_mixed_bound (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M)
    {I s t : Set ℝ} {x : ℝ → ℝ} {ell : ℝ × ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 2 x s) (hell : ContDiffOn ℝ 3 ell (I ×ˢ t))
    (hm : MapsTo x s t)
    (hxB : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ z ∈ s,
      |iteratedDerivWithin j x s z| ≤ K)
    (hlo : ∀ z ∈ s, K⁻¹ ≤ derivWithin x s z)
    (hellB : ∀ u ∈ I, ∀ j : ℕ, j ≤ 2 → ∀ y ∈ t,
      |iteratedDerivWithin j (fun ξ => partialU (I ×ˢ t) ell (u,ξ)) t y| ≤ M) :
    ∀ u ∈ I, ∀ j : ℕ, j ≤ 2 → ∀ z ∈ s,
      |iteratedDerivWithin j
        (fun ξ => partialU (I ×ˢ s)
          (fun p => ell (p.1,x p.2)+Real.log (derivWithin x s p.2)) (u,ξ)) s z| ≤
          3*M*(K+1)^2 := by
  have hK0 : 0 < K := by linarith
  have hJ : ContDiffOn ℝ 1 (fun ξ => Real.log (derivWithin x s ξ)) s :=
    (hx.derivWithin hs (m := 1) (by norm_num)).log
      (fun y hy => ((inv_pos.mpr hK0).trans_le (hlo y hy)).ne')
  intro u hu j hj z hz
  have hfu : ContDiffOn ℝ 2 (fun y => partialU (I ×ˢ t) ell (u,y)) t :=
    (Calc.contDiffOn_partialU (hI.prod ht) hell).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hu,hy⟩)
  have he : EqOn
      (fun ξ => partialU (I ×ˢ s)
        (fun p => ell (p.1,x p.2)+Real.log (derivWithin x s p.2)) (u,ξ))
      ((fun y => partialU (I ×ˢ t) ell (u,y)) ∘ x) s := by
    intro y hy
    exact bncdCH_partialU_corrected hI hs (hx.of_le (by norm_num))
      (hell.of_le (by norm_num)) hJ hm hu hy
  rw [iteratedDerivWithin_congr he hz]
  exact bncdCH_composition_bound_two K M hK0.le hM hs ht hx hfu hm hxB (hellB u hu) j hj z hz

end CriticalCollapse.BnChainB
