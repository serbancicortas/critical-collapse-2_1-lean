module

public import CriticalCollapse.Proofs.GGGou2.Persistence

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set Goursat GGGou

/-- Graph node GG-GOU (GTCONT-GAPS Step E, L.164-170): transport by a prescribed
`C^n` forcing preserves `C^n` regularity from a characteristic edge, at every order. -/
theorem transport_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (n : ℕ) {g H : ℝ × ℝ → E}
    (hg : ContinuousOn g (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hH : ContDiffOn ℝ n H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (he : ContDiffOn ℝ n (fun u => g (u, v₀)) (uIcc u₀ u₁))
    (hdv : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun t => g (p.1, t)) (H p) (uIcc v₀ v₁) p.2) :
    ContDiffOn ℝ n g (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  cases n with
  | zero => exact contDiffOn_zero.mpr hg
  | succ n =>
    have hQ : UniqueDiffOn ℝ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
      uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
        (rectangle_interior_nonempty hu hv)
    have hgu : URegular (uIcc u₀ u₁) (uIcc v₀ v₁) (n + 1) g :=
      parameter_regular (n + 1) hu (U := univ) (Φ := fun z : E × E => z.1)
        isOpen_univ (convex_univ) (ContDiff.contDiffOn (by fun_prop)) hg
        (uRegular_of_contDiffOn hQ hH) he (fun _ _ => mem_univ _) hdv
    exact contDiffOn_of_uRegular_and_vDerivative ordConnected_uIcc ordConnected_uIcc
      ⟨u₀, left_mem_uIcc, u₁, right_mem_uIcc, hu⟩ (rectangle_interior_nonempty hu hv)
      hgu (hH.of_le (by norm_cast; omega)) hdv

/-- Graph node GG-GOU (GTCONT-GAPS Step E, L.164-170): once `X` is
`C^k`, the radius is `C^(k+1)`, because its forcing has no derivative slots and the
two radius edge traces have the extra order. No radius lower bound is needed here. -/
theorem ggGou_radius_extra_order {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (k : ℕ) (hX : ContDiffOn ℝ k X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k + 1 : ℕ) (fun u => (X (u, v₀)).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k + 1 : ℕ) (fun v => (X (u₀, v)).1) (uIcc v₀ v₁)) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun p => (X p).1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  let I := uIcc u₀ u₁
  let J := uIcc v₀ v₁
  let Q := I ×ˢ J
  let H : ℝ × ℝ → ℝ := fun p => Λ / 2 * Real.exp (X p).2.1 * (X p).1
  obtain ⟨hXc, hAc, hBc, hdu, hdv, hdvA⟩ := hsol
  have hH : ContDiffOn ℝ k H Q := (contDiffOn_const.mul hX.snd.fst.exp).mul hX.fst
  have hAr : ContinuousOn (fun p => (A p).1) Q := hAc.fst
  have hBr : ContinuousOn (fun p => (B p).1) Q := hBc.fst
  have hdvAr : ∀ p ∈ Q,
      HasDerivWithinAt (fun t => (A (p.1, t)).1) (H p) J p.2 := fun p hp => (hdvA p hp).fst
  have hduBr : ∀ p ∈ Q,
      HasDerivWithinAt (fun s => (B (s, p.2)).1) (H p) I p.1 :=
    Calc.b0Schwarz_mixedPartials ordConnected_uIcc ordConnected_uIcc
      ⟨v₀, left_mem_uIcc, v₁, right_mem_uIcc, hv⟩ hXc.fst hAr hBr hH.continuousOn
      (fun p hp => (hdu p hp).fst) (fun p hp => (hdv p hp).fst) hdvAr
  have heA : ContDiffOn ℝ k (fun u => (A (u, v₀)).1) I :=
    contDiffOn_edge_derivative (uniqueDiffOn_uIcc_of_ne hu) hrB
      (fun u hu' => (hdu (u, v₀) ⟨hu', left_mem_uIcc⟩).fst)
  have heB : ContDiffOn ℝ k (fun v => (B (u₀, v)).1) J :=
    contDiffOn_edge_derivative (uniqueDiffOn_uIcc_of_ne hv) hrL
      (fun v hv' => (hdv (u₀, v) ⟨left_mem_uIcc, hv'⟩).fst)
  have hAnew := transport_contDiffOn hu hv k hAr hH heA hdvAr
  have hBswap : ContDiffOn ℝ k (fun p => (B (p.2, p.1)).1) (J ×ˢ I) :=
    transport_contDiffOn hv hu k
      (hBr.comp (Continuous.continuousOn (by fun_prop)) (fun _ hp => ⟨hp.2, hp.1⟩))
      (hH.comp ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn) (fun _ hp => ⟨hp.2, hp.1⟩)) heB
      (fun p hp => hduBr (p.2, p.1) ⟨hp.2, hp.1⟩)
  have hBnew : ContDiffOn ℝ k (fun p => (B p).1) Q :=
    hBswap.comp ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn) (fun _ hp => ⟨hp.2, hp.1⟩)
  exact contDiffOn_succ_of_slices (n := k) (convex_uIcc _ _) (convex_uIcc _ _)
    (rectangle_interior_nonempty hu hv) hXc.fst hAnew hBnew
    (fun p hp => (hdu p hp).fst) (fun p hp => (hdv p hp).fst)

/-- Graph node GG-GOU, conclusion (a) (GTCONT-GAPS L.89; Steps D-E): full
`C^k` persistence and the extra radius order, under exactly the source edge orders. -/
theorem ggGou_regularity {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k (fun v => X (u₀, v)) (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k + 1 : ℕ) (fun u => (X (u, v₀)).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k + 1 : ℕ) (fun v => (X (u₀, v)).1) (uIcc v₀ v₁)) :
    ContDiffOn ℝ k X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
    ContDiffOn ℝ (k + 1 : ℕ) (fun p => (X p).1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  have hX := ggGou_contDiffOn hu hv hsol hr n (by simpa [Nat.add_comm] using hXB)
    (by simpa [Nat.add_comm] using hXL)
  have hX' : ContDiffOn ℝ (1 + n : ℕ) X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
    simpa [Nat.add_comm] using hX
  exact ⟨hX', ggGou_radius_extra_order hu hv hsol (1 + n) hX' hrB hrL⟩

end CriticalCollapse.GGGou2
