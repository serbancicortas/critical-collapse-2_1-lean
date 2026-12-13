module

public import Mathlib
public import CriticalCollapse.Proofs.GGGou.WaveC2

@[expose] public section

/-!
# GG-GOU, the induction step `m = 2 → 3`

 §2.1, Steps A-D with `m = 2` (L.94-170). Notation:
`F = F(X, A, B)` (`waveF`), `A = ∂_u X`, `B = ∂_v X`, `A_uu = ∂_u A`, `B_vv = ∂_v B`.
At order 2 the jet is `(X, A, B, A_uu, F, B_vv)`; the top component in the `u`-direction is `A_uu`
and `Ψ₂(J₂X) = DF(X, A, B)·(A, A_uu, F) = ∂_u[F(Z)]` (the auxiliary function of L.100-110).

* Step A/B (mixed words): `∂_u F = DF·(A, A_uu, F)`, `∂_v F = DF·(B, F, B_vv)` (chain rule),
  `∂_v A_uu = ∂_u F`, `∂_u B_vv = ∂_v F` (Schwarz–Clairaut, `schwarz_E3`);
* Step A (Volterra identity at order 2): `A_uu(u,v) = A_uu(u,v₀) + ∫_{v₀}^v ∂_u F` (FTC);
* Step C (pure words): `∂_u A_uu`, `∂_v B_vv` exist and are continuous
  (`stepC_pure_derivative` with `Φ = Ψ₂`).

The general step `m → m+1` has exactly this shape with `Ψ_m` in place of `Ψ₂`
(`stepC_pure_derivative` is stated for an arbitrary `C¹` map `Φ` on a convex open set, arbitrary
normed spaces of jets).
-/

namespace CriticalCollapse
namespace GGGou

open Set Goursat

/-- The nonlinearity as a function of the 1-jet `w = (X, A, B)`. -/
noncomputable def wF (Λ : ℝ) (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  waveF Λ w.1 w.2.1 w.2.2

/-- The domain `{r ≠ 0}` of the 1-jet. -/
def jetS : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) := {w | w.1.1 ≠ 0}

lemma isOpen_jetS : IsOpen jetS := isOpen_ne_fun (by fun_prop) continuous_const

lemma contDiffOn_wF (Λ : ℝ) : ContDiffOn ℝ 2 (wF Λ) jetS := by
  unfold wF waveF
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · exact ContDiff.contDiffOn (by fun_prop)
  · exact ContDiff.contDiffOn (by fun_prop)
  · refine ContDiffOn.div (by fun_prop) (by fun_prop) ?_
    intro w hw
    have : w.1.1 ≠ 0 := hw
    exact mul_ne_zero two_ne_zero this

lemma hasFDerivAt_wF (Λ : ℝ) {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hw : w ∈ jetS) :
    HasFDerivAt (wF Λ) (fderiv ℝ (wF Λ) w) w :=
  (((contDiffOn_wF Λ).differentiableOn (by norm_num) w hw).differentiableAt
    (isOpen_jetS.mem_nhds hw)).hasFDerivAt

lemma continuousOn_fderiv_wF (Λ : ℝ) : ContinuousOn (fderiv ℝ (wF Λ)) jetS :=
  (contDiffOn_wF Λ).continuousOn_fderiv_of_isOpen isOpen_jetS (by norm_num)

/-- The open convex set `{r > 0}` in the order-2 jet space `(((X, A, B), F), top)`. -/
def posR2 : Set ((((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ)) :=
  {z | 0 < z.1.1.1.1}

lemma isOpen_posR2 : IsOpen posR2 := isOpen_lt continuous_const (by fun_prop)

lemma convex_posR2 : Convex ℝ posR2 := by
  intro z hz w hw a b ha hb hab
  show 0 < (a • z + b • w).1.1.1.1
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have hz' : 0 < z.1.1.1.1 := hz
  have hw' : 0 < w.1.1.1.1 := hw
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp only [zero_add] at hab; subst hab; simpa using hw'
  · have := mul_pos h hz'; have := mul_nonneg hb hw'.le; linarith

/-- `Ψ₂` is `C¹` on `{r > 0}` for any choice of the direction vector (a smooth function of `z`). -/
lemma contDiffOn_psi2 (Λ : ℝ)
    {d : ((((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ)) →
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hd : ContDiff ℝ 1 d) :
    ContDiffOn ℝ 1 (fun z => fderiv ℝ (wF Λ) z.1.1 (d z)) posR2 := by
  have hD : ContDiffOn ℝ 1 (fun w => fderiv ℝ (wF Λ) w) jetS :=
    (contDiffOn_wF Λ).fderiv_of_isOpen isOpen_jetS (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun z :
      ((((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ)) =>
      fderiv ℝ (wF Λ) z.1.1) posR2 :=
    hD.comp (contDiff_fst.comp contDiff_fst).contDiffOn
      (fun z hz => show z.1.1.1.1 ≠ 0 from ne_of_gt hz)
  exact h1.clm_apply hd.contDiffOn

/-- Order-`n` edge regularity is inherited by the tangential derivative. -/
lemma contDiffOn_of_hasDerivWithinAt {f a : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ (n + 1) f s)
    (ha : ∀ u ∈ s, HasDerivWithinAt f (a u) s u) : ContDiffOn ℝ n a s :=
  (hf.derivWithin hs (by norm_cast)).congr (fun u hu => ((ha u hu).derivWithin (hs u hu)).symm)

lemma exists_deriv_of_contDiffOn_one {f : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ 1 f s) :
    ∃ f' : ℝ → ℝ × ℝ × ℝ, ContinuousOn f' s ∧ ∀ u ∈ s, HasDerivWithinAt f (f' u) s u :=
  ⟨derivWithin f s, hf.continuousOn_derivWithin hs le_rfl,
    fun u hu => (hf.differentiableOn one_ne_zero u hu).hasDerivWithinAt⟩

/-- **Graph node GG-GOU, induction step `m = 2 → 3`** ( §2.1,
Steps A-C at `m = 2`, L.94-162). On `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (any size, any corner), let
`(X, A, B)` be a `C¹` solution of the wave system with `r > 0`, whose second-order slice derivatives
exist and are continuous (`∂_u A = A_uu`, `∂_v B = B_vv`, `∂_v A = ∂_u B = F`: the conclusion of
`ggGou_secondOrder`), and whose edge traces are `C³`. Then all third-order slice derivatives exist
and are continuous on `Q`: `∂_u A_uu = A_uuu`, `∂_v A_uu = ∂_u F = DuF`, `∂_v F = DvF`,
`∂_u B_vv = DvF`, `∂_v B_vv = B_vvv`. -/
theorem ggGou_step23 {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B Auu Bvv : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (hXB : ContDiffOn ℝ 3 (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ 3 (fun v => X (u₀, v)) (uIcc v₀ v₁))
    (hAuuc : ContinuousOn Auu (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hBvvc : ContinuousOn Bvv (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hAuud : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun s => A (s, p.2)) (Auu p) (uIcc u₀ u₁) p.1)
    (hBvvd : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun t => B (p.1, t)) (Bvv p) (uIcc v₀ v₁) p.2)
    (hduB : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun s => B (s, p.2)) (waveF Λ (X p) (A p) (B p)) (uIcc u₀ u₁) p.1) :
    ∃ Auuu Bvvv DuF DvF : ℝ × ℝ → ℝ × ℝ × ℝ,
      ContinuousOn Auuu (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContinuousOn Bvvv (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContinuousOn DuF (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContinuousOn DvF (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => Auu (s, p.2)) (Auuu p) (uIcc u₀ u₁) p.1) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun t => Auu (p.1, t)) (DuF p) (uIcc v₀ v₁) p.2) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => waveF Λ (X (s, p.2)) (A (s, p.2)) (B (s, p.2))) (DuF p)
          (uIcc u₀ u₁) p.1) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun t => waveF Λ (X (p.1, t)) (A (p.1, t)) (B (p.1, t))) (DvF p)
          (uIcc v₀ v₁) p.2) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => Bvv (s, p.2)) (DvF p) (uIcc u₀ u₁) p.1) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun t => Bvv (p.1, t)) (Bvvv p) (uIcc v₀ v₁) p.2) := by
  set I := uIcc u₀ u₁ with hI
  set J := uIcc v₀ v₁ with hJ
  set Q := I ×ˢ J with hQ
  obtain ⟨hXc, hAc, hBc, hdu, hdv, hdvA⟩ := hsol
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => waveF Λ (X p) (A p) (B p) with hF
  have hFc : ContinuousOn F Q :=
    (continuousOn_waveF Λ).comp (hXc.prodMk (hAc.prodMk hBc)) (fun p hp => (hr p hp).ne')
  set w : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun p => (X p, A p, B p) with hw
  have hwc : ContinuousOn w Q := hXc.prodMk (hAc.prodMk hBc)
  have hwS : ∀ p ∈ Q, w p ∈ jetS := fun p hp => (hr p hp).ne'
  have hFw : ∀ p, F p = wF Λ (w p) := fun p => rfl
  -- Steps A/B: chain rule for `∂_u F`, `∂_v F`
  set DuF : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => fderiv ℝ (wF Λ) (w p) (A p, Auu p, F p) with hDuF
  set DvF : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => fderiv ℝ (wF Λ) (w p) (B p, F p, Bvv p) with hDvF
  have hDw : ContinuousOn (fun p => fderiv ℝ (wF Λ) (w p)) Q :=
    (continuousOn_fderiv_wF Λ).comp hwc hwS
  have hDuFc : ContinuousOn DuF Q := hDw.clm_apply (hAc.prodMk (hAuuc.prodMk hFc))
  have hDvFc : ContinuousOn DvF Q := hDw.clm_apply (hBc.prodMk (hFc.prodMk hBvvc))
  have hFu : ∀ p ∈ Q, HasDerivWithinAt (fun s => F (s, p.2)) (DuF p) I p.1 := by
    intro p hp
    have hs : HasDerivWithinAt (fun s => w (s, p.2)) (A p, Auu p, F p) I p.1 :=
      (hdu p hp).prodMk ((hAuud p hp).prodMk (hduB p hp))
    exact (hasFDerivAt_wF Λ (hwS p hp)).comp_hasDerivWithinAt p.1 hs
  have hFv : ∀ p ∈ Q, HasDerivWithinAt (fun t => F (p.1, t)) (DvF p) J p.2 := by
    intro p hp
    have hs : HasDerivWithinAt (fun t => w (p.1, t)) (B p, F p, Bvv p) J p.2 :=
      (hdv p hp).prodMk ((hdvA p hp).prodMk (hBvvd p hp))
    exact (hasFDerivAt_wF Λ (hwS p hp)).comp_hasDerivWithinAt p.2 hs
  -- Step B: Schwarz–Clairaut for the mixed third-order words
  have hInt : I.Nontrivial := ⟨u₀, left_mem_uIcc, u₁, right_mem_uIcc, hu⟩
  have hJnt : J.Nontrivial := ⟨v₀, left_mem_uIcc, v₁, right_mem_uIcc, hv⟩
  have hduBvv : ∀ p ∈ Q, HasDerivWithinAt (fun s => Bvv (s, p.2)) (DvF p) I p.1 :=
    schwarz_E3 ordConnected_uIcc ordConnected_uIcc hJnt hBc hFc hBvvc hDvFc hduB hBvvd hFv
  have hdvAuu : ∀ p ∈ Q, HasDerivWithinAt (fun t => Auu (p.1, t)) (DuF p) J p.2 := by
    have h := schwarz_E3 (I := J) (J := I) ordConnected_uIcc ordConnected_uIcc hInt
      (g := fun q => A (q.2, q.1)) (gu := fun q => F (q.2, q.1)) (gv := fun q => Auu (q.2, q.1))
      (gvu := fun q => DuF (q.2, q.1))
      (hAc.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
      (hFc.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
      (hAuuc.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
      (hDuFc.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
      (fun q hq => hdvA (q.2, q.1) ⟨hq.2, hq.1⟩) (fun q hq => hAuud (q.2, q.1) ⟨hq.2, hq.1⟩)
      (fun q hq => hFu (q.2, q.1) ⟨hq.2, hq.1⟩)
    exact fun p hp => h (p.2, p.1) ⟨hp.2, hp.1⟩
  -- edge data of order 3
  have hUI : UniqueDiffOn ℝ I := uniqueDiffOn_uIcc_of_ne hu
  have hUJ : UniqueDiffOn ℝ J := uniqueDiffOn_uIcc_of_ne hv
  have hAB2 : ContDiffOn ℝ 2 (fun u => A (u, v₀)) I :=
    contDiffOn_of_hasDerivWithinAt (n := 2) hUI hXB
      (fun u hu' => hdu (u, v₀) ⟨hu', left_mem_uIcc⟩)
  have hAuuB1 : ContDiffOn ℝ 1 (fun u => Auu (u, v₀)) I :=
    contDiffOn_of_hasDerivWithinAt (n := 1) hUI hAB2
      (fun u hu' => hAuud (u, v₀) ⟨hu', left_mem_uIcc⟩)
  have hBL2 : ContDiffOn ℝ 2 (fun v => B (u₀, v)) J :=
    contDiffOn_of_hasDerivWithinAt (n := 2) hUJ hXL
      (fun v hv' => hdv (u₀, v) ⟨left_mem_uIcc, hv'⟩)
  have hBvvL1 : ContDiffOn ℝ 1 (fun v => Bvv (u₀, v)) J :=
    contDiffOn_of_hasDerivWithinAt (n := 1) hUJ hBL2
      (fun v hv' => hBvvd (u₀, v) ⟨left_mem_uIcc, hv'⟩)
  obtain ⟨eB', heB'c, heB'd⟩ := exists_deriv_of_contDiffOn_one hUI hAuuB1
  obtain ⟨eL', heL'c, heL'd⟩ := exists_deriv_of_contDiffOn_one hUJ hBvvL1
  -- Step C, `u`-direction: `g = A_uu`, `W = ((X, A, B), F)`, `W' = ((A, A_uu, F), ∂_u F)`
  obtain ⟨Auuu, hAuuuc, hAuuud⟩ := stepC_pure_derivative (E := ℝ × ℝ × ℝ)
    (E' := ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ)) hu (g := Auu)
    (W := fun p => (w p, F p)) (W' := fun p => ((A p, Auu p, F p), DuF p))
    (e := fun u => Auu (u, v₀)) (e' := eB')
    (Φ := fun z => fderiv ℝ (wF Λ) z.1.1 (z.1.1.2.1, z.2, z.1.2)) (U := posR2) isOpen_posR2
    convex_posR2 (contDiffOn_psi2 Λ (by fun_prop)) hAuuc (hwc.prodMk hFc)
    ((hAc.prodMk (hAuuc.prodMk hFc)).prodMk hDuFc)
    (fun p hp => ((hdu p hp).prodMk ((hAuud p hp).prodMk (hduB p hp))).prodMk (hFu p hp))
    heB'c heB'd (fun p hp => hr p hp)
    (by
      intro p hp
      have hsub : uIcc v₀ p.2 ⊆ J := uIcc_subset_uIcc left_mem_uIcc hp.2
      exact ftc_uIcc (f := fun t => Auu (p.1, t)) (f' := fun t => DuF (p.1, t))
        (fun y hy => (hdvAuu (p.1, y) ⟨hp.1, hsub hy⟩).mono hsub)
        (hDuFc.comp (Continuous.continuousOn (by fun_prop)) (fun y hy => ⟨hp.1, hsub hy⟩)))
  -- Step C, `v`-direction on the reflected rectangle: `g̃(t, s) = B_vv(s, t)`
  obtain ⟨Bt, hBtc, hBtd⟩ := stepC_pure_derivative (E := ℝ × ℝ × ℝ)
    (E' := ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ))
    (u₀ := v₀) (u₁ := v₁) (v₀ := u₀) (v₁ := u₁) hv
    (g := fun q => Bvv (q.2, q.1)) (W := fun q => (w (q.2, q.1), F (q.2, q.1)))
    (W' := fun q => ((B (q.2, q.1), F (q.2, q.1), Bvv (q.2, q.1)), DvF (q.2, q.1)))
    (e := fun v => Bvv (u₀, v)) (e' := eL')
    (Φ := fun z => fderiv ℝ (wF Λ) z.1.1 (z.1.1.2.2, z.1.2, z.2)) (U := posR2) isOpen_posR2
    convex_posR2 (contDiffOn_psi2 Λ (by fun_prop))
    (hBvvc.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
    ((hwc.prodMk hFc).comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
    (((hBc.prodMk (hFc.prodMk hBvvc)).prodMk hDvFc).comp (Continuous.continuousOn (by fun_prop))
      (fun q hq => ⟨hq.2, hq.1⟩))
    (fun q hq => ((hdv (q.2, q.1) ⟨hq.2, hq.1⟩).prodMk ((hdvA (q.2, q.1) ⟨hq.2, hq.1⟩).prodMk
      (hBvvd (q.2, q.1) ⟨hq.2, hq.1⟩))).prodMk (hFv (q.2, q.1) ⟨hq.2, hq.1⟩))
    heL'c heL'd (fun q hq => hr (q.2, q.1) ⟨hq.2, hq.1⟩)
    (by
      intro q hq
      have hsub : uIcc u₀ q.2 ⊆ I := uIcc_subset_uIcc left_mem_uIcc hq.2
      exact ftc_uIcc (f := fun s => Bvv (s, q.1)) (f' := fun s => DvF (s, q.1))
        (fun x hx => (hduBvv (x, q.1) ⟨hsub hx, hq.1⟩).mono hsub)
        (hDvFc.comp (Continuous.continuousOn (by fun_prop)) (fun x hx => ⟨hsub hx, hq.1⟩)))
  refine ⟨Auuu, fun p => Bt (p.2, p.1), DuF, DvF, hAuuuc,
    hBtc.comp (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨hp.2, hp.1⟩), hDuFc, hDvFc,
    hAuuud, hdvAuu, hFu, hFv, hduBvv, fun p hp => hBtd (p.2, p.1) ⟨hp.2, hp.1⟩⟩

/-- **Graph node GG-GOU, case `k = 3`** ( §2.1, Step D with
`k = 3`): a `C¹` solution `(X, A, B)` of the wave system on `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (any
size, any corner, any `Λ`) with `r > 0` and `C³` edge traces has all iterated slice derivatives of
order `≤ 3` on `Q`, continuous on `Q`: the second-order ones `A_uu`, `F = ∂_v A = ∂_u B`, `B_vv`
and the third-order ones `∂_u A_uu`, `∂_v A_uu = ∂_u F`, `∂_v F = ∂_u B_vv`, `∂_v B_vv`. -/
theorem ggGou_thirdOrder {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (hXB : ContDiffOn ℝ 3 (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ 3 (fun v => X (u₀, v)) (uIcc v₀ v₁)) :
    ∃ Auu Bvv Auuu Bvvv DuF DvF : ℝ × ℝ → ℝ × ℝ × ℝ,
      ContinuousOn Auu (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContinuousOn Bvv (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContinuousOn (fun p => waveF Λ (X p) (A p) (B p)) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => A (s, p.2)) (Auu p) (uIcc u₀ u₁) p.1) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun t => B (p.1, t)) (Bvv p) (uIcc v₀ v₁) p.2) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun t => A (p.1, t)) (waveF Λ (X p) (A p) (B p)) (uIcc v₀ v₁) p.2) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => B (s, p.2)) (waveF Λ (X p) (A p) (B p)) (uIcc u₀ u₁) p.1) ∧
      ContinuousOn Auuu (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContinuousOn Bvvv (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContinuousOn DuF (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContinuousOn DvF (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => Auu (s, p.2)) (Auuu p) (uIcc u₀ u₁) p.1) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun t => Auu (p.1, t)) (DuF p) (uIcc v₀ v₁) p.2) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => waveF Λ (X (s, p.2)) (A (s, p.2)) (B (s, p.2))) (DuF p)
          (uIcc u₀ u₁) p.1) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun t => waveF Λ (X (p.1, t)) (A (p.1, t)) (B (p.1, t))) (DvF p)
          (uIcc v₀ v₁) p.2) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun s => Bvv (s, p.2)) (DvF p) (uIcc u₀ u₁) p.1) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        HasDerivWithinAt (fun t => Bvv (p.1, t)) (Bvvv p) (uIcc v₀ v₁) p.2) := by
  obtain ⟨Auu, Bvv, h1, h2, h3, h4, h5, h6, h7⟩ := ggGou_secondOrder hu hv hsol hr
    (hXB.of_le (by norm_num)) (hXL.of_le (by norm_num))
  obtain ⟨Auuu, Bvvv, DuF, DvF, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ :=
    ggGou_step23 hu hv hsol hr hXB hXL h1 h2 h4 h5 h7
  exact ⟨Auu, Bvv, Auuu, Bvvv, DuF, DvF, h1, h2, h3, h4, h5, h6, h7, k1, k2, k3, k4, k5, k6, k7,
    k8, k9, k10⟩

end GGGou
end CriticalCollapse
