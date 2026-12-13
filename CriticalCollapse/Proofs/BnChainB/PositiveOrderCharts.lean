module

public import CriticalCollapse.Proofs.BnChainB.SliceCharts
public import CriticalCollapse.Proofs.BnChainB.PaperMixed

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull Filter
open scoped Topology
open scoped ContDiff

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), pure jets of positive
order at one point of a closed chart side. The estimate uses only
source jets of positive order at the corresponding point. -/
theorem bncdCH_positive_order_composition
    {K M : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    {s t : Set ℝ} {x f : ℝ → ℝ} {z : ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 3 x s) (hf : ContDiffOn ℝ 3 f t)
    (hmap : MapsTo x s t) (hz : z ∈ s)
    (hxB : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |iteratedDerivWithin j x s z| ≤ K)
    (hfB : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |iteratedDerivWithin j f t (x z)| ≤ M) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |iteratedDerivWithin j (f ∘ x) s z| ≤ 5*M*K^3 := by
  have hf1 := hfB 1 (by omega) (by omega)
  have hf2 := hfB 2 (by omega) (by omega)
  have hf3 := hfB 3 (by omega) (by omega)
  have hx1 := hxB 1 (by omega) (by omega)
  have hx2 := hxB 2 (by omega) (by omega)
  have hx3 := hxB 3 (by omega) (by omega)
  simp only [iteratedDerivWithin_one] at hf1 hx1
  have he := bncdCH_chain_rules hs ht hx hf hmap hz
  have hK2 : K ≤ K^2 := by nlinarith [mul_nonneg (show 0 ≤ K-1 by linarith) (show 0 ≤ K by linarith)]
  have hK3 : K^2 ≤ K^3 := by
    have h := mul_le_mul_of_nonneg_right hK (sq_nonneg K)
    nlinarith
  intro j hj hj3
  interval_cases j
  · rw [iteratedDerivWithin_one,he.1,abs_mul]
    refine (mul_le_mul hf1 hx1 (abs_nonneg _) hM).trans ?_
    have h := mul_le_mul_of_nonneg_left (hK2.trans hK3) hM
    nlinarith [mul_nonneg hM (pow_nonneg (show 0 ≤ K by linarith) 3)]
  · rw [he.2.1]
    calc
      _ ≤ |iteratedDerivWithin 2 f t (x z)*(derivWithin x s z)^2|+
          |derivWithin f t (x z)*iteratedDerivWithin 2 x s z| := abs_add_le _ _
      _ ≤ M*K^2 + M*K := by simp only [abs_mul,abs_pow]; gcongr
      _ ≤ 5*M*K^3 := by
        have h₁ := mul_le_mul_of_nonneg_left hK3 hM
        have h₂ := mul_le_mul_of_nonneg_left (hK2.trans hK3) hM
        nlinarith [mul_nonneg hM (pow_nonneg (show 0 ≤ K by linarith) 3)]
  · rw [he.2.2]
    calc
      _ ≤ |iteratedDerivWithin 3 f t (x z)*(derivWithin x s z)^3|+
          |3*iteratedDerivWithin 2 f t (x z)*iteratedDerivWithin 2 x s z*
            derivWithin x s z|+|derivWithin f t (x z)*iteratedDerivWithin 3 x s z| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M*K^3 + 3*M*K*K + M*K := by
        simp only [abs_mul,abs_pow,show |(3:ℝ)| = 3 by norm_num]
        gcongr
      _ ≤ 5*M*K^3 := by
        have h₁ := mul_le_mul_of_nonneg_left hK3 hM
        have h₂ := mul_le_mul_of_nonneg_left (hK2.trans hK3) hM
        nlinarith

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), field and logarithmic
lapse transfer using only positive-order source jets. The scalar and
lapse are read on the original closed domains along matching slices. -/
theorem bncdCH_positive_order_on_slices (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (D Dsrc : Set (ℝ × ℝ)) (s t : Set ℝ) (u : ℝ)
      (x : ℝ → ℝ) (f ell F L : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ D → UniqueDiffOn ℝ Dsrc →
      UniqueDiffOn ℝ s → UniqueDiffOn ℝ t →
      ContDiffOn ℝ 3 F D → ContDiffOn ℝ 3 L D →
      ContDiffOn ℝ 3 f Dsrc → ContDiffOn ℝ 3 ell Dsrc →
      (∀ z ∈ s, (u,z) ∈ D) → (∀ y ∈ t, (u,y) ∈ Dsrc) →
      ContDiffOn ℝ 4 x s → MapsTo x s t →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ s, |iteratedDerivWithin j x s z| ≤ K) →
      (∀ z ∈ s, K⁻¹ ≤ derivWithin x s z) →
      (∀ z ∈ s, F (u,z) = f (u,x z) ∧
        L (u,z) = ell (u,x z)+Real.log (derivWithin x s z)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ y ∈ t,
        |((partialV Dsrc)^[j] f) (u,y)| ≤ M ∧ |((partialV Dsrc)^[j] ell) (u,y)| ≤ M) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ z ∈ s,
        |((partialV D)^[j] F) (u,z)| ≤ C ∧ |((partialV D)^[j] L) (u,z)| ≤ C := by
  obtain ⟨A,hA,hLog⟩ := bncdCH_log_jacobian K hK
  have hnonneg : 0 ≤ 5*M*K^3 := by positivity
  refine ⟨5*M*K^3+A,by linarith,?_⟩
  intro D Dsrc s t u x f ell F L hD hDs hs ht hF hL hf hell hline hlineSrc
    hx hmap hxB hlo heq hsrc j hj hj3 z hz
  have htrace (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 3 g Dsrc) :
      ContDiffOn ℝ 3 (fun y => g (u,y)) t :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) hlineSrc
  have hjet (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 3 g Dsrc)
      (hb : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ y ∈ t,
        |((partialV Dsrc)^[k] g) (u,y)| ≤ M) :
      |iteratedDerivWithin j ((fun y => g (u,y)) ∘ x) s z| ≤ 5*M*K^3 := by
    refine bncdCH_positive_order_composition hK hM hs ht (hx.of_le (by norm_num))
      (htrace g hg) hmap hz (fun k hk hk3 => hxB k hk (by omega) z hz) ?_ j hj hj3
    intro k hk hk3
    rw [bncdTU_slice_jet hDs ht u hlineSrc k (hg.of_le (by exact_mod_cast hk3)) (x z) (hmap hz)]
    exact hb k hk hk3 (x z) (hmap hz)
  obtain ⟨hlog, hlogB⟩ := hLog s hs x hx hxB hlo
  have hφ := hjet f hf (fun k hk hk3 y hy => (hsrc k hk hk3 y hy).1)
  have hEll := hjet ell hell (fun k hk hk3 y hy => (hsrc k hk hk3 y hy).2)
  have hj' : (j : ℕ∞ω) ≤ 3 := by exact_mod_cast hj3
  rw [← bncdTU_slice_jet hD hs u hline j (hF.of_le hj') z hz,
      ← bncdTU_slice_jet hD hs u hline j (hL.of_le hj') z hz,
      iteratedDerivWithin_congr (fun y hy => (heq y hy).1) hz,
      iteratedDerivWithin_congr (fun y hy => (heq y hy).2) hz]
  have hcomp : ContDiffOn ℝ 3 (fun y => ell (u,x y)) s :=
    (htrace ell hell).comp (hx.of_le (by norm_num)) hmap
  rw [iteratedDerivWithin_fun_add hz hs ((hcomp.of_le hj') z hz) ((hlog.of_le hj') z hz)]
  exact ⟨hφ.trans (le_add_of_nonneg_right hA.le),
    (abs_add_le _ _).trans (add_le_add hEll (hlogB j hj3 z hz))⟩

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), the closed-side interior
condition is inherited by the paper chart. Only the original source
domain is required to lie in the closure of its interior. -/
theorem bncdCH_paper_closure_interior
    {I J J' : Set ℝ} {D : Set (ℝ × ℝ)} {x xi : ℝ → ℝ}
    (hx : IsIncrDiffeoOn 4 x xi J J') (hsub : D ⊆ I ×ˢ J')
    (hcl : D ⊆ closure (interior D)) :
    paperChartDomain I J x D ⊆ closure (interior (paperChartDomain I J x D)) := by
  let P := paperChartDomain I J x D
  let F := fun p : ℝ × ℝ => (p.1,x p.2)
  let G := fun p : ℝ × ℝ => (p.1,xi p.2)
  have hInvN (y : ℝ) (hy : y ∈ interior J') : J ∈ 𝓝 (xi y) := by
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    have hLeft : y-δ/2 ∈ J' := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show y-δ/2-y = -(δ/2) by ring,
        abs_neg, abs_of_pos (by positivity)]
      linarith)
    have hRight : y+δ/2 ∈ J' := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show y+δ/2-y = δ/2 by ring,
        abs_of_pos (by positivity)]
      linarith)
    have hly := hx.symm.strictMonoOn hLeft (interior_subset hy) (by linarith : y-δ/2 < y)
    have hyr := hx.symm.strictMonoOn (interior_subset hy) hRight (by linarith : y < y+δ/2)
    exact mem_of_superset (Ioo_mem_nhds hly hyr)
      (fun _ hz => hx.ordConnected.out (hx.mapsTo_inv hLeft) (hx.mapsTo_inv hRight)
        ⟨hz.1.le,hz.2.le⟩)
  have hGint : MapsTo G (interior D) (interior P) := by
    intro q hq
    have hBox := interior_mono hsub hq
    rw [interior_prod_eq] at hBox
    have hJ := hInvN q.2 hBox.2
    have hBoxN : I ×ˢ J ∈ 𝓝 (G q) :=
      prod_mem_nhds_iff.mpr ⟨mem_interior_iff_mem_nhds.mp hBox.1, hJ⟩
    have hxC : ContinuousAt x (xi q.2) :=
      (hx.contDiffOn.continuousOn _ (hx.mapsTo_inv (interior_subset hBox.2))).continuousAt hJ
    have hFC : ContinuousAt F (G q) :=
      by
      have hs : ContinuousAt (fun p : ℝ × ℝ => x p.2) (G q) :=
        ContinuousAt.comp' hxC continuousAt_snd
      exact continuousAt_fst.prodMk hs
    have hFG : F (G q) = q := Prod.ext rfl (hx.rightInvOn (interior_subset hBox.2))
    have hPre : F ⁻¹' interior D ∈ 𝓝 (G q) := by
      apply hFC.preimage_mem_nhds
      rw [hFG]
      exact isOpen_interior.mem_nhds hq
    apply mem_interior_iff_mem_nhds.mpr (mem_of_superset (inter_mem hBoxN hPre) ?_)
    intro p hp
    exact ⟨hp.1, show F p ∈ D from interior_subset (show F p ∈ interior D from hp.2)⟩
  intro p hp
  have hq : F p ∈ D := hp.2
  have hGP : G (F p) = p := Prod.ext rfl (hx.leftInvOn hp.1.2)
  have hGc : ContinuousOn G (I ×ˢ J') :=
    continuousOn_fst.prodMk (hx.contDiffOn_inv.continuousOn.comp continuousOn_snd (fun _ h => h.2))
  have hc := (hGc _ (hsub hq)).mono (interior_subset.trans hsub)
  simpa only [hGP] using hc.mem_closure (hcl hq) hGint

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), pure and mixed estimates
for one solution on closed source and target pieces. The chart norm is
given on its original interval and restricts to each contained slice.
Positive-order pure estimates require no zeroth-order source bound. -/
theorem bncdCH_paper_pure_mixed (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (Λ : ℝ) (I J J' : Set ℝ) (x xi : ℝ → ℝ)
      (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      I.OrdConnected → I.Nontrivial → IsIncrDiffeoOn 4 x xi J J' →
      D ⊆ I ×ˢ J' → IsDoubleNullSolution 3 Λ D Ω r φ →
      D ⊆ closure (interior D) →
      let P := paperChartDomain I J x D
      let O := fun p => Real.log (paperChartLapse J x Ω p)
      let ell := fun p => Real.log (Ω p)
      (∀ z ∈ J, K⁻¹ ≤ derivWithin x J z) →
      (∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ z ∈ J, |iteratedDerivWithin k x J z| ≤ K) →
      ∀ (s t : Set ℝ) (u : ℝ), UniqueDiffOn ℝ s → UniqueDiffOn ℝ t →
      (∀ z ∈ s, (u,z) ∈ P) →
      (∀ y ∈ t, (u,y) ∈ D) → MapsTo x s t →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ y ∈ t,
        |((partialV D)^[j] r) (u,y)| + |((partialV D)^[j] φ) (u,y)| +
        |((partialV D)^[j] ell) (u,y)| ≤ M) →
      (∀ j : ℕ, j ≤ 2 → ∀ y ∈ t,
        |partialU D ((partialV D)^[j] r) (u,y)| +
        |partialU D ((partialV D)^[j] φ) (u,y)| +
        |partialU D ((partialV D)^[j] ell) (u,y)| ≤ M) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ z ∈ s,
        |((partialV P)^[j] (paperChartField x r)) (u,z)| +
        |((partialV P)^[j] (paperChartField x φ)) (u,z)| +
        |((partialV P)^[j] O) (u,z)| ≤ C) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ z ∈ s,
        |partialU P ((partialV P)^[j] (paperChartField x r)) (u,z)| +
        |partialU P ((partialV P)^[j] (paperChartField x φ)) (u,z)| +
        |partialU P ((partialV P)^[j] O) (u,z)| ≤ C := by
  obtain ⟨A,hA,hPure⟩ := bncdCH_positive_order_on_slices K M hK hM
  obtain ⟨B,hB,hMixed⟩ := bncdCH_paper_mixed K M hK hM
  refine ⟨max (3*A) B, hB.trans_le (le_max_right _ _), ?_⟩
  intro Λ I J J' x xi D Ω r φ hI hIn hx hsub hsol hcl P O ell hlo hjet
    s t u hs ht hline hlineSrc hmap hSrcPure hSrcMixed
  have hclP := bncdCH_paper_closure_interior hx hsub hcl
  have R := bn05_chart_from_diffeo hI hIn hx hsub
  have hpaper := bn05_paper_representation R hsol
  have hSJ : s ⊆ J := fun z hz => (R.sub (hline z hz)).2
  have hrestrict (k : ℕ) (hk : k ≤ 4) (z : ℝ) (hz : z ∈ s) :
      iteratedDerivWithin k x s z = iteratedDerivWithin k x J z := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hSJ hs hx.uniqueDiffOn
      (hx.contDiffOn.of_le (by exact_mod_cast hk)) hz]
  have hJetLocal (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (z : ℝ) (hz : z ∈ s) :
      |iteratedDerivWithin k x s z| ≤ K := by
    rw [hrestrict k hk4 z hz]
    exact hjet k hk1 hk4 z (hSJ hz)
  refine ⟨?_,?_⟩
  · have hlog : ContDiffOn ℝ 3 ell D :=
      hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
    have hlogP : ContDiffOn ℝ 3 O P :=
      hpaper.2.2.1.log (fun p hp => (hpaper.2.2.2.2.2.1 p hp).ne')
    have hxprime (z : ℝ) (hz : z ∈ s) :
        derivWithin x s z = derivWithin x J z := by
      simpa only [iteratedDerivWithin_one] using hrestrict 1 (by norm_num) z hz
    have hlogId (z : ℝ) (hz : z ∈ s) :
        O (u,z) = ell (u,x z)+Real.log (derivWithin x s z) := by
      rw [hxprime z hz]
      exact Real.log_mul (hsol.2.2.2.2.2.1 _ (hline z hz).2).ne'
        (hx.derivWithin_pos (by norm_num) (hSJ hz)).ne'
    have hSource (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) (y : ℝ) (hy : y ∈ t) :
        |((partialV D)^[j] r) (u,y)| ≤ M ∧
        |((partialV D)^[j] φ) (u,y)| ≤ M ∧
        |((partialV D)^[j] ell) (u,y)| ≤ M := by
      have hb := hSrcPure j hj hj3 y hy
      have ha1 := abs_nonneg (((partialV D)^[j] r) (u,y))
      have ha2 := abs_nonneg (((partialV D)^[j] φ) (u,y))
      have ha3 := abs_nonneg (((partialV D)^[j] ell) (u,y))
      exact ⟨by linarith,by linarith,by linarith⟩
    have transfer (f : ℝ × ℝ → ℝ)
        (hf : ContDiffOn ℝ 3 f D) (hF : ContDiffOn ℝ 3 (paperChartField x f) P)
        (hb : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ y ∈ t, |((partialV D)^[j] f) (u,y)| ≤ M) :=
      hPure P D s t u x f ell (paperChartField x f) O hpaper.2.1 hsol.2.1 hs ht
        hF hlogP hf hlog hline hlineSrc (hx.contDiffOn.mono hSJ) hmap hJetLocal
        (fun z hz => by rw [hxprime z hz]; exact hlo z (hSJ hz))
        (fun z hz => ⟨rfl,hlogId z hz⟩)
        (fun j hj hj3 y hy => ⟨hb j hj hj3 y hy,(hSource j hj hj3 y hy).2.2⟩)
    intro j hj hj3 z hz
    have hr := transfer r (hsol.2.2.2.1.of_le (by norm_num))
      (hpaper.2.2.2.1.of_le (by norm_num)) (fun k hk hk3 y hy => (hSource k hk hk3 y hy).1)
      j hj hj3 z hz
    have hφ := transfer φ hsol.2.2.2.2.1 hpaper.2.2.2.2.1
      (fun k hk hk3 y hy => (hSource k hk hk3 y hy).2.1) j hj hj3 z hz
    exact (show _ ≤ 3*A by linarith [hr.1, hφ.1, hr.2]).trans (le_max_left _ _)
  · intro j hj z hz
    exact (hMixed Λ I J J' x xi D Ω r φ hI hIn hx hsub hsol hcl hclP hlo
      s t u hs ht hline hlineSrc hmap hJetLocal hSrcMixed j hj z hz).trans (le_max_right _ _)

end CriticalCollapse.BnChainB
