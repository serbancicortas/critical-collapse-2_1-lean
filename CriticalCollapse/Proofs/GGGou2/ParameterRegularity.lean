module

public import CriticalCollapse.Proofs.GGGou2.Directional
public import CriticalCollapse.Proofs.GGGou.WaveC2

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set Goursat GGGou

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The first tangent lift of the Volterra nonlinearity (GTCONT-GAPS L.100-110,
L.159): the original equation and its parameter derivative as a single system. -/
noncomputable def tangentLift (Φ : E' × E → E) : (E' × E') × (E × E) → E × E :=
  fun z => (Φ (z.1.1, z.2.1), fderiv ℝ Φ (z.1.1, z.2.1) (z.1.2, z.2.2))

/-- The tangent jet domain, with positivity/open-set restriction only on the
original variables (GTCONT-GAPS L.100-110, L.118-120). -/
def tangentDomain (U : Set (E' × E)) : Set ((E' × E') × (E × E)) :=
  {z | (z.1.1, z.2.1) ∈ U}

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- Graph node GG-GOU (GTCONT-GAPS L.100-110): the tangent domain is open. -/
theorem isOpen_tangentDomain {U : Set (E' × E)} (hU : IsOpen U) :
    IsOpen (tangentDomain U) := hU.preimage (by fun_prop)

/-- Graph node GG-GOU (GTCONT-GAPS L.118-120): lifting preserves convexity. -/
theorem convex_tangentDomain {U : Set (E' × E)} (hU : Convex ℝ U) :
    Convex ℝ (tangentDomain U) := by
  intro z hz w hw a b ha hb hab
  change a • (z.1.1, z.2.1) + b • (w.1.1, w.2.1) ∈ U
  exact hU hz hw ha hb hab

/-- Graph node GG-GOU (GTCONT-GAPS L.100-110): differentiation of a `C^(n+1)`
nonlinearity gives a `C^n` tangent jet nonlinearity. -/
theorem contDiffOn_tangentLift {U : Set (E' × E)} (hU : IsOpen U) {n : ℕ}
    {Φ : E' × E → E} (hΦ : ContDiffOn ℝ (n + 1 : ℕ) Φ U) :
    ContDiffOn ℝ n (tangentLift Φ) (tangentDomain U) := by
  have hbase : ContDiff ℝ n (fun z : (E' × E') × (E × E) => (z.1.1, z.2.1)) := by fun_prop
  have hdir : ContDiff ℝ n (fun z : (E' × E') × (E × E) => (z.1.2, z.2.2)) := by fun_prop
  have hD : ContDiffOn ℝ n (fderiv ℝ Φ) U :=
    hΦ.fderiv_of_isOpen hU (by push_cast; exact le_rfl)
  exact ((hΦ.of_le (by norm_cast; omega)).comp hbase.contDiffOn (fun _ hz => hz)).prodMk
    ((hD.comp hbase.contDiffOn (fun _ hz => hz)).clm_apply hdir.contDiffOn)

/-- Graph node GG-GOU (GTCONT-GAPS L.100-110): chain rule in the tangent jet
recursion, with actual within-interval parameter derivatives. -/
theorem hasDerivWithinAt_tangentLift {U : Set (E' × E)} (hU : IsOpen U)
    {Φ : E' × E → E} (hΦ : ContDiffOn ℝ 1 Φ U)
    {W : ℝ → E'} {g : ℝ → E} {W' : E'} {g' : E} {I : Set ℝ} {u : ℝ}
    (hW : HasDerivWithinAt W W' I u) (hg : HasDerivWithinAt g g' I u)
    (hz : (W u, g u) ∈ U) :
    HasDerivWithinAt (fun s => Φ (W s, g s))
      (fderiv ℝ Φ (W u, g u) (W', g')) I u :=
  ((hΦ.differentiableOn one_ne_zero _ hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    |>.comp_hasDerivWithinAt u (hW.prodMk hg)

/-- Graph node GG-GOU (GTCONT-GAPS L.87, L.115): the tangential derivative
inherits one fewer order of regularity from the edge data. -/
theorem contDiffOn_edge_derivative {f a : ℝ → E} {I : Set ℝ} {n : ℕ}
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ (n + 1 : ℕ) f I)
    (ha : ∀ u ∈ I, HasDerivWithinAt f (a u) I u) : ContDiffOn ℝ n a I :=
  (hf.derivWithin hI (by push_cast; exact le_rfl)).congr
    (fun u hu => ((ha u hu).derivWithin (hI u hu)).symm)

/-- Graph node GG-GOU (GTCONT-GAPS L.115-162): smooth dependence on the
characteristic parameter for the nonlinear Volterra system, at every finite order.
The proof iterates Step C and the tangent jet recursion. No Volterra solve or
restriction on either side length is used. -/
theorem parameter_regular [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (n : ℕ) {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁)
    {g : ℝ × ℝ → E} {W : ℝ × ℝ → E'} {Φ : E' × E → E} {U : Set (E' × E)}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hΦ : ContDiffOn ℝ n Φ U)
    (hg : ContinuousOn g (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hW : URegular (uIcc u₀ u₁) (uIcc v₀ v₁) n W)
    (he : ContDiffOn ℝ n (fun u => g (u, v₀)) (uIcc u₀ u₁))
    (hZU : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, (W p, g p) ∈ U)
    (hdv : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun t => g (p.1, t)) (Φ (W p, g p)) (uIcc v₀ v₁) p.2) :
    URegular (uIcc u₀ u₁) (uIcc v₀ v₁) n g := by
  induction n generalizing E E' with
  | zero => exact hg
  | succ n ih =>
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    let I := uIcc u₀ u₁
    let J := uIcc v₀ v₁
    let Q := I ×ˢ J
    have hWlow := hW.of_succ
    obtain ⟨hWc, W', hW', hWd⟩ := hW
    have hΦ1 : ContDiffOn ℝ 1 Φ U := hΦ.of_le (by norm_cast; omega)
    let H : ℝ × ℝ → E := fun p => Φ (W p, g p)
    have hH : ContinuousOn H Q := hΦ.continuousOn.comp (hWc.prodMk hg) hZU
    let e' := derivWithin (fun u => g (u, v₀)) I
    have he' : ContDiffOn ℝ n e' I := he.derivWithin (uniqueDiffOn_uIcc_of_ne hu)
      (by push_cast; exact le_rfl)
    have hed : ∀ u ∈ I, HasDerivWithinAt (fun s => g (s, v₀)) (e' u) I u :=
      fun u hu' => (he.differentiableOn (by simp) u hu').hasDerivWithinAt
    obtain ⟨a, hac, had⟩ := stepC_pure_derivative hu hU hUc hΦ1 hg hWc hW'.continuousOn
      hWd he'.continuousOn hed hZU (by
        intro p hp
        have hsub : uIcc v₀ p.2 ⊆ J := uIcc_subset_uIcc left_mem_uIcc hp.2
        exact ftc_uIcc (f := fun t => g (p.1, t)) (f' := fun t => H (p.1, t))
          (fun t ht => (hdv (p.1, t) ⟨hp.1, hsub ht⟩).mono hsub)
          (hH.comp (Continuous.continuousOn (by fun_prop)) (fun t ht => ⟨hp.1, hsub ht⟩)))
    let Hu : ℝ × ℝ → E := fun p => fderiv ℝ Φ (W p, g p) (W' p, a p)
    have hD : ContinuousOn (fderiv ℝ Φ) U :=
      hΦ1.continuousOn_fderiv_of_isOpen hU le_rfl
    have hHuc : ContinuousOn Hu Q :=
      (hD.comp (hWc.prodMk hg) hZU).clm_apply (hW'.continuousOn.prodMk hac)
    have hHud : ∀ p ∈ Q, HasDerivWithinAt (fun s => H (s, p.2)) (Hu p) I p.1 :=
      fun p hp => hasDerivWithinAt_tangentLift hU hΦ1 (hWd p hp) (had p hp) (hZU p hp)
    have hav := schwarz_finite_reverse ordConnected_uIcc ordConnected_uIcc
      (show I.Nontrivial from ⟨u₀, left_mem_uIcc, u₁, right_mem_uIcc, hu⟩)
      hg hac hH hHuc had hdv hHud
    have hea : ContDiffOn ℝ n (fun u => a (u, v₀)) I :=
      contDiffOn_edge_derivative (uniqueDiffOn_uIcc_of_ne hu) he
        (fun u hu' => had (u, v₀) ⟨hu', left_mem_uIcc⟩)
    have hpair : URegular I J n (fun p => (g p, a p)) :=
      ih (E := E × E) (E' := E' × E') (g := fun p => (g p, a p))
        (W := fun p => (W p, W' p)) (Φ := tangentLift Φ) (U := tangentDomain U)
        (isOpen_tangentDomain hU) (convex_tangentDomain hUc) (contDiffOn_tangentLift hU hΦ)
        (hg.prodMk hac) (hWlow.prodMk hW')
        ((he.of_le (by norm_cast; omega)).prodMk hea) hZU
        (fun p hp => (hdv p hp).prodMk (hav p hp))
    exact ⟨hg, a, hpair.clm (ContinuousLinearMap.snd ℝ E E), had⟩

end CriticalCollapse.GGGou2
