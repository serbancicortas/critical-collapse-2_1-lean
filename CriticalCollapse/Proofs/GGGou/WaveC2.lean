module

public import Mathlib
public import CriticalCollapse.Proofs.GGGou.StepC
public import CriticalCollapse.Proofs.Goursat.GT17

@[expose] public section

/-!
# GG-GOU at `k = 2`: second-order persistence for `C¹` solutions of the wave system

 §2.1, Steps A-D with `m = 1` (L.94-170). The rectangle
`Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` has any side lengths and any corner `c = (u₀, v₀)`; `Λ ∈ ℝ` is
arbitrary. A `C¹` solution in the sense of GT-17 step 1 (`IsC1WaveSolution`, landed in
`Proofs/Goursat/GT17.lean r > 0`
and `C²` edge traces has all second-order slice derivatives, continuous on `Q`:
`∂_u A`, `∂_v B` (Step C, pure words) and `∂_v A = ∂_u B = F(X, A, B)` (Steps A-B, mixed words).
-/

namespace CriticalCollapse
namespace GGGou

open Set Goursat

/-- The open convex set `{r > 0}` in the jet space `((X, ·), ·)`. -/
def posR : Set (((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ)) := {z | 0 < z.1.1.1}

lemma isOpen_posR : IsOpen posR :=
  isOpen_lt continuous_const (by fun_prop)

lemma convex_posR : Convex ℝ posR := by
  intro z hz w hw a b ha hb hab
  show 0 < (a • z + b • w).1.1.1
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have hz' : 0 < z.1.1.1 := hz
  have hw' : 0 < w.1.1.1 := hw
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp only [zero_add] at hab; subst hab; simpa using hw'
  · have := mul_pos h hz'; have := mul_nonneg hb hw'.le; linarith

/-- `waveF` is smooth on `{r ≠ 0}`, in the jet slot order `((X, B), A)`. -/
lemma contDiffOn_waveF_u (Λ : ℝ) :
    ContDiffOn ℝ 1 (fun z : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) =>
      waveF Λ z.1.1 z.2 z.1.2) posR := by
  unfold waveF
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · exact ContDiff.contDiffOn (by fun_prop)
  · exact ContDiff.contDiffOn (by fun_prop)
  · refine ContDiffOn.div (by fun_prop) (by fun_prop) ?_
    intro z hz
    have : 0 < z.1.1.1 := hz
    positivity

/-- `waveF` is smooth on `{r ≠ 0}`, in the jet slot order `((X, A), B)`. -/
lemma contDiffOn_waveF_v (Λ : ℝ) :
    ContDiffOn ℝ 1 (fun z : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) =>
      waveF Λ z.1.1 z.1.2 z.2) posR := by
  have hlin : ContDiffOn ℝ 1
      (fun z : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) => ((z.1.1, z.2), z.1.2)) posR :=
    ContDiff.contDiffOn (by fun_prop)
  have h := (contDiffOn_waveF_u Λ).comp hlin (fun z hz => hz)
  exact h

/-- FTC on an oriented interval: `f v = f v₀ + ∫_{v₀}^v f'`. -/
lemma ftc_uIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {a b : ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivWithinAt f (f' x) (uIcc a b) x)
    (hf' : ContinuousOn f' (uIcc a b)) :
    f b = f a + ∫ x in a..b, f' x := by
  have hcont : ContinuousOn f (uIcc a b) := fun x hx => (hf x hx).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    have hmem : uIcc a b ∈ nhds x := by
      rw [uIcc]; exact Icc_mem_nhds hx.1 hx.2
    exact ((hf x (Ioo_subset_Icc_self hx)).hasDerivAt hmem).hasDerivWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hf'.intervalIntegrable]
  abel

/-- Edge datum of class `C²`: the tangential derivative `A(·, v₀)` of `X(·, v₀)` has a continuous
derivative on the edge. -/
lemma edge_deriv_of_contDiffOn {f a : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ 2 f s) (ha : ∀ u ∈ s, HasDerivWithinAt f (a u) s u) :
    ∃ a' : ℝ → ℝ × ℝ × ℝ, ContinuousOn a' s ∧ ∀ u ∈ s, HasDerivWithinAt a (a' u) s u := by
  have h1 : ContDiffOn ℝ 1 (derivWithin f s) s := hf.derivWithin hs (by norm_num)
  have h0 : ContDiffOn ℝ 0 (derivWithin (derivWithin f s) s) s := h1.derivWithin hs (by norm_num)
  have heq : EqOn a (derivWithin f s) s := fun u hu => ((ha u hu).derivWithin (hs u hu)).symm
  refine ⟨derivWithin (derivWithin f s) s, h0.continuousOn, fun u hu => ?_⟩
  exact ((h1.differentiableOn one_ne_zero u hu).hasDerivWithinAt).congr_of_mem heq hu

/-- **Graph node GG-GOU, case `k = 2`** ( §2.1, L.66-174, Steps
A-D at `m = 1`): let `Λ ∈ ℝ` and `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` a characteristic rectangle of any
side lengths with data corner `(u₀, v₀)` in any quadrant. Let `(X, A, B)` be a `C¹` solution of the
reduced wave system on `Q` (`X = (r, ω, φ)`, `A = ∂_u X`, `B = ∂_v X`, `∂_v A = F(X, A, B)`) with
`r > 0` on `Q`, whose edge traces `X(·, v₀)`, `X(u₀, ·)` are `C²`. Then every second-order iterated
slice derivative of `X` exists on `Q` (one-sided at `∂Q`) and is continuous on `Q`:
`∂_u A = Auu`, `∂_v B = Bvv` (continuous) and `∂_v A = ∂_u B = F(X, A, B)` (continuous). -/
theorem ggGou_secondOrder {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (hXB : ContDiffOn ℝ 2 (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ 2 (fun v => X (u₀, v)) (uIcc v₀ v₁)) :
    ∃ Auu Bvv : ℝ × ℝ → ℝ × ℝ × ℝ,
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
        HasDerivWithinAt (fun s => B (s, p.2)) (waveF Λ (X p) (A p) (B p)) (uIcc u₀ u₁) p.1) := by
  set I := uIcc u₀ u₁ with hI
  set J := uIcc v₀ v₁ with hJ
  set Q := I ×ˢ J with hQ
  obtain ⟨hXc, hAc, hBc, hdu, hdv, hdvA⟩ := hsol
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => waveF Λ (X p) (A p) (B p) with hF
  have hFc : ContinuousOn F Q :=
    (continuousOn_waveF Λ).comp (hXc.prodMk (hAc.prodMk hBc)) (fun p hp => (hr p hp).ne')
  -- Step B at `m = 1` (Schwarz–Clairaut): `∂_u B = F`
  have hJnt : J.Nontrivial := ⟨v₀, left_mem_uIcc, v₁, right_mem_uIcc, hv⟩
  have hduB := schwarz_E3 ordConnected_uIcc ordConnected_uIcc hJnt hXc hAc hBc hFc hdu hdv hdvA
  -- edge data
  have hUI : UniqueDiffOn ℝ I := uniqueDiffOn_uIcc_of_ne hu
  have hUJ : UniqueDiffOn ℝ J := uniqueDiffOn_uIcc_of_ne hv
  obtain ⟨eB', heB'c, heB'd⟩ := edge_deriv_of_contDiffOn (a := fun u => A (u, v₀)) hUI hXB
    (fun u hu' => hdu (u, v₀) ⟨hu', left_mem_uIcc⟩)
  obtain ⟨eL', heL'c, heL'd⟩ := edge_deriv_of_contDiffOn (a := fun v => B (u₀, v)) hUJ hXL
    (fun v hv' => hdv (u₀, v) ⟨left_mem_uIcc, hv'⟩)
  -- Step C, `u`-direction: `g = A`, `W = (X, B)`, `W' = (A, F)`
  obtain ⟨Auu, hAuuc, hAuud⟩ := stepC_pure_derivative (E := ℝ × ℝ × ℝ)
    (E' := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) hu (g := A) (W := fun p => (X p, B p))
    (W' := fun p => (A p, F p)) (e := fun u => A (u, v₀)) (e' := eB')
    (Φ := fun z => waveF Λ z.1.1 z.2 z.1.2) (U := posR) isOpen_posR convex_posR
    (contDiffOn_waveF_u Λ) hAc (hXc.prodMk hBc) (hAc.prodMk hFc)
    (fun p hp => (hdu p hp).prodMk (hduB p hp)) heB'c heB'd (fun p hp => hr p hp)
    (by
      intro p hp
      have hsub : uIcc v₀ p.2 ⊆ J := uIcc_subset_uIcc left_mem_uIcc hp.2
      exact ftc_uIcc (f := fun t => A (p.1, t)) (f' := fun t => F (p.1, t))
        (fun y hy => (hdvA (p.1, y) ⟨hp.1, hsub hy⟩).mono hsub)
        (hFc.comp (Continuous.continuousOn (by fun_prop)) (fun y hy => ⟨hp.1, hsub hy⟩)))
  -- Step C, `v`-direction, on the reflected rectangle: `g̃(t, s) = B(s, t)`
  obtain ⟨Bt, hBtc, hBtd⟩ := stepC_pure_derivative (E := ℝ × ℝ × ℝ)
    (E' := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (u₀ := v₀) (u₁ := v₁) (v₀ := u₀) (v₁ := u₁) hv
    (g := fun q => B (q.2, q.1)) (W := fun q => (X (q.2, q.1), A (q.2, q.1)))
    (W' := fun q => (B (q.2, q.1), F (q.2, q.1))) (e := fun v => B (u₀, v)) (e' := eL')
    (Φ := fun z => waveF Λ z.1.1 z.1.2 z.2) (U := posR) isOpen_posR convex_posR
    (contDiffOn_waveF_v Λ)
    (hBc.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
    ((hXc.prodMk hAc).comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
    ((hBc.prodMk hFc).comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
    (fun q hq => (hdv (q.2, q.1) ⟨hq.2, hq.1⟩).prodMk (hdvA (q.2, q.1) ⟨hq.2, hq.1⟩))
    heL'c heL'd (fun q hq => hr (q.2, q.1) ⟨hq.2, hq.1⟩)
    (by
      intro q hq
      have hsub : uIcc u₀ q.2 ⊆ I := uIcc_subset_uIcc left_mem_uIcc hq.2
      exact ftc_uIcc (f := fun s => B (s, q.1)) (f' := fun s => F (s, q.1))
        (fun x hx => (hduB (x, q.1) ⟨hsub hx, hq.1⟩).mono hsub)
        (hFc.comp (Continuous.continuousOn (by fun_prop)) (fun x hx => ⟨hsub hx, hq.1⟩)))
  refine ⟨Auu, fun p => Bt (p.2, p.1), hAuuc,
    hBtc.comp (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨hp.2, hp.1⟩), hFc,
    hAuud, fun p hp => hBtd (p.2, p.1) ⟨hp.2, hp.1⟩, hdvA, hduB⟩

end GGGou
end CriticalCollapse
