module

public import CriticalCollapse.Proofs.GGGou2.ParameterRegularity
public import CriticalCollapse.Proofs.GGGou2.LowOrders

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set Goursat GGGou

/-- Graph node GG-GOU (GTCONT-GAPS L.74-78): the nonlinearity is smooth to any
finite order on the positive-radius jet domain, for every real `Λ`. -/
theorem contDiffOn_waveF_u_all (Λ : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun z : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) =>
      waveF Λ z.1.1 z.2 z.1.2) posR := by
  unfold waveF
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · exact ContDiff.contDiffOn (by fun_prop)
  · exact ContDiff.contDiffOn (by fun_prop)
  · refine ContDiffOn.div (by fun_prop) (by fun_prop) ?_
    intro z hz
    have : 0 < z.1.1.1 := hz
    positivity

/-- Graph node GG-GOU (GTCONT-GAPS L.74-78): the symmetric slot order used
for the `v`-parameter bootstrap. -/
theorem contDiffOn_waveF_v_all (Λ : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun z : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) =>
      waveF Λ z.1.1 z.1.2 z.2) posR := by
  have hlin : ContDiffOn ℝ n
      (fun z : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) =>
        ((z.1.1, z.2), z.1.2)) posR := by fun_prop
  exact (contDiffOn_waveF_u_all Λ n).comp hlin (fun _ hz => hz)

/-- Graph node GG-GOU (GTCONT-GAPS L.70, L.87): a prescribed tangential
slice derivative inherits one fewer order of full regularity. -/
theorem contDiffOn_uField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} (hI : UniqueDiffOn ℝ I) (hQ : UniqueDiffOn ℝ (I ×ˢ J))
    {n : ℕ} {f a : ℝ × ℝ → E} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (I ×ˢ J))
    (ha : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => f (s, p.2)) (a p) I p.1) :
    ContDiffOn ℝ n a (I ×ˢ J) :=
  (contDiffOn_sliceU hQ hf).congr (fun p hp =>
    (hI p.1 hp.1).eq_deriv I (ha p hp)
      (hasDerivWithinAt_sliceU hp (hf.differentiableOn (by simp) p hp)))

/-- Graph node GG-GOU (GTCONT-GAPS Steps C-D, L.115-162): the general
`C^(n+1) → C^(n+2)` bootstrap, on the whole rectangle. -/
theorem ggGou_step {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (n : ℕ) (hX : ContDiffOn ℝ (n + 1 : ℕ) X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hXB : ContDiffOn ℝ (n + 2 : ℕ) (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ (n + 2 : ℕ) (fun v => X (u₀, v)) (uIcc v₀ v₁)) :
    ContDiffOn ℝ (n + 2 : ℕ) X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  let I := uIcc u₀ u₁
  let J := uIcc v₀ v₁
  let Q := I ×ˢ J
  let F : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => waveF Λ (X p) (A p) (B p)
  have hint := rectangle_interior_nonempty hu hv
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _)) hint
  have hI := uniqueDiffOn_uIcc_of_ne hu
  have hJ := uniqueDiffOn_uIcc_of_ne hv
  obtain ⟨hXc, hAc, hBc, hdu, hdv, hdvA⟩ := hsol
  have hFc : ContinuousOn F Q :=
    (continuousOn_waveF Λ).comp (hXc.prodMk (hAc.prodMk hBc)) (fun p hp => (hr p hp).ne')
  have hduB := schwarz_finite ordConnected_uIcc ordConnected_uIcc
    (show J.Nontrivial from ⟨v₀, left_mem_uIcc, v₁, right_mem_uIcc, hv⟩)
    hXc hAc hBc hFc hdu hdv hdvA
  have hA : ContDiffOn ℝ n A Q := contDiffOn_uField hI hQ hX hdu
  have hXswap : ContDiffOn ℝ (n + 1 : ℕ) (fun p => X (p.2, p.1)) (J ×ˢ I) :=
    hX.comp ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn) (fun _ hp => ⟨hp.2, hp.1⟩)
  have hQswap : UniqueDiffOn ℝ (J ×ˢ I) :=
    uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _)) (rectangle_interior_nonempty hv hu)
  have hBswap : ContDiffOn ℝ n (fun p => B (p.2, p.1)) (J ×ˢ I) :=
    contDiffOn_uField hJ hQswap hXswap (fun p hp => hdv (p.2, p.1) ⟨hp.2, hp.1⟩)
  have hB : ContDiffOn ℝ n B Q := by
    have h : ContDiffOn ℝ n (fun p : ℝ × ℝ => B (p.1, p.2)) Q := hBswap.comp ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn) (fun _ hp => ⟨hp.2, hp.1⟩)
    exact h
  have hF : ContDiffOn ℝ n F Q :=
    (contDiffOn_waveF_u_all Λ n).comp
      (((hX.of_le (by norm_cast; omega)).prodMk hB).prodMk hA) (fun p hp => hr p hp)
  have hWu : URegular I J (n + 1) (fun p => (X p, B p)) :=
    (uRegular_of_contDiffOn hQ hX).prodMk
      ⟨hBc, F, uRegular_of_contDiffOn hQ hF, hduB⟩
  have hAB : ContDiffOn ℝ (n + 1 : ℕ) (fun u => A (u, v₀)) I :=
    contDiffOn_edge_derivative hI (by simpa [Nat.add_assoc] using hXB)
      (fun u hu' => hdu (u, v₀) ⟨hu', left_mem_uIcc⟩)
  have hAu : URegular I J (n + 1) A :=
    parameter_regular (n + 1) hu isOpen_posR convex_posR (contDiffOn_waveF_u_all Λ (n + 1))
      hAc hWu hAB (fun p hp => hr p hp) hdvA
  have hAnew : ContDiffOn ℝ (n + 1 : ℕ) A Q :=
    contDiffOn_of_uRegular_and_vDerivative ordConnected_uIcc ordConnected_uIcc
      ⟨u₀, left_mem_uIcc, u₁, right_mem_uIcc, hu⟩ hint hAu hF hdvA
  have hFswap : ContDiffOn ℝ n (fun p => F (p.2, p.1)) (J ×ˢ I) :=
    hF.comp ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn) (fun _ hp => ⟨hp.2, hp.1⟩)
  have hWv : URegular J I (n + 1) (fun p => (X (p.2, p.1), A (p.2, p.1))) :=
    (uRegular_of_contDiffOn hQswap hXswap).prodMk
      ⟨hAc.comp (Continuous.continuousOn (by fun_prop)) (fun _ hp => ⟨hp.2, hp.1⟩),
        _, uRegular_of_contDiffOn hQswap hFswap,
        fun p hp => hdvA (p.2, p.1) ⟨hp.2, hp.1⟩⟩
  have hBL : ContDiffOn ℝ (n + 1 : ℕ) (fun v => B (u₀, v)) J :=
    contDiffOn_edge_derivative hJ (by simpa [Nat.add_assoc] using hXL)
      (fun v hv' => hdv (u₀, v) ⟨left_mem_uIcc, hv'⟩)
  have hBv : URegular J I (n + 1) (fun p => B (p.2, p.1)) :=
    parameter_regular (n + 1) hv isOpen_posR convex_posR (contDiffOn_waveF_v_all Λ (n + 1))
      (hBc.comp (Continuous.continuousOn (by fun_prop)) (fun _ hp => ⟨hp.2, hp.1⟩))
      hWv hBL (fun p hp => hr (p.2, p.1) ⟨hp.2, hp.1⟩)
      (fun p hp => hduB (p.2, p.1) ⟨hp.2, hp.1⟩)
  have hBnewSwap : ContDiffOn ℝ (n + 1 : ℕ) (fun p => B (p.2, p.1)) (J ×ˢ I) :=
    contDiffOn_of_uRegular_and_vDerivative ordConnected_uIcc ordConnected_uIcc
      ⟨v₀, left_mem_uIcc, v₁, right_mem_uIcc, hv⟩ (rectangle_interior_nonempty hv hu)
      hBv hFswap (fun p hp => hduB (p.2, p.1) ⟨hp.2, hp.1⟩)
  have hBnew : ContDiffOn ℝ (n + 1 : ℕ) B Q :=
    hBnewSwap.comp ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn) (fun _ hp => ⟨hp.2, hp.1⟩)
  exact contDiffOn_succ_of_slices (n := n + 1) (convex_uIcc _ _) (convex_uIcc _ _) hint
    hXc hAnew hBnew hdu hdv

/-- Graph node GG-GOU (GTCONT-GAPS Step D, L.160-162): persistence
of `C^k` on the whole closed characteristic rectangle, for every positive finite
order, every corner and every real cosmological constant. -/
theorem ggGou_contDiffOn {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (n : ℕ) (hXB : ContDiffOn ℝ (n + 1 : ℕ) (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ (n + 1 : ℕ) (fun v => X (u₀, v)) (uIcc v₀ v₁)) :
    ContDiffOn ℝ (n + 1 : ℕ) X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  induction n with
  | zero =>
    exact contDiffOn_succ_of_slices (n := 0) (convex_uIcc _ _) (convex_uIcc _ _)
      (rectangle_interior_nonempty hu hv) hsol.1 (contDiffOn_zero.mpr hsol.2.1)
      (contDiffOn_zero.mpr hsol.2.2.1) hsol.2.2.2.1 hsol.2.2.2.2.1
  | succ n ih =>
    exact ggGou_step hu hv hsol hr n
      (ih (hXB.of_le (by norm_cast; omega)) (hXL.of_le (by norm_cast; omega))) hXB hXL

end CriticalCollapse.GGGou2
