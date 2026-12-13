module

public import Mathlib
public import CriticalCollapse.Proofs.Goursat.GT17Bridge
public import CriticalCollapse.Proofs.Goursat.Bielecki2D
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

/-!
# Graph node GT-17: uniqueness of `C¹` solutions on a characteristic rectangle

 §2.8, GT-17 (rev. 3), L.609-624. Unknown `X = (r, ω, φ)`,
`ω = log Ω²`, nonlinearity `F = waveF Λ`; `A = ∂_u X`, `B = ∂_v X`. The rectangle is
`Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁`, of any size and in any of the four quadrants at its data corner
`c = (u₀, v₀)`; the edges through `c` are `L = {u₀} × I_v` and `B = I_u × {v₀}`.
-/

namespace CriticalCollapse
namespace Goursat

open Set

/-- A `C¹` solution of the reduced wave system on `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁`
( GT-17 step 1, L.615): `X, A, B` are continuous on `Q`, `A = ∂_u X` and
`B = ∂_v X` (slice derivatives, one-sided at `∂Q`), and `∂_v (∂_u X) = ∂_v A` exists on `Q` and
equals `F(X, A, B)`. (`X ∈ C¹(Q)` implies these with `A = ∂_u X`, `B = ∂_v X`.) -/
def IsC1WaveSolution (Λ u₀ u₁ v₀ v₁ : ℝ) (X A B : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContinuousOn X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧ ContinuousOn A (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
  ContinuousOn B (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
  (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
    HasDerivWithinAt (fun s => X (s, p.2)) (A p) (uIcc u₀ u₁) p.1) ∧
  (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
    HasDerivWithinAt (fun t => X (p.1, t)) (B p) (uIcc v₀ v₁) p.2) ∧
  (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
    HasDerivWithinAt (fun t => A (p.1, t)) (waveF Λ (X p) (A p) (B p)) (uIcc v₀ v₁) p.2)

lemma uniqueDiffOn_uIcc_of_ne {a b : ℝ} (h : a ≠ b) : UniqueDiffOn ℝ (uIcc a b) := by
  unfold uIcc; exact uniqueDiffOn_Icc (inf_lt_sup.2 h)

lemma continuousOn_sliceU {E : Type*} [TopologicalSpace E] {I J I' : Set ℝ} {g : ℝ × ℝ → E}
    (hg : ContinuousOn g (I ×ˢ J)) {v : ℝ} (hv : v ∈ J) (hI' : I' ⊆ I) :
    ContinuousOn (fun s => g (s, v)) I' :=
  hg.comp (Continuous.continuousOn (by fun_prop)) (fun _ hs => ⟨hI' hs, hv⟩)

lemma continuousOn_sliceV {E : Type*} [TopologicalSpace E] {I J J' : Set ℝ} {g : ℝ × ℝ → E}
    (hg : ContinuousOn g (I ×ˢ J)) {u : ℝ} (hu : u ∈ I) (hJ' : J' ⊆ J) :
    ContinuousOn (fun t => g (u, t)) J' :=
  hg.comp (Continuous.continuousOn (by fun_prop)) (fun _ ht => ⟨hu, hJ' ht⟩)

/-- `F(X, A, B)` is continuous on `Q` along a solution with `r ≥ r₀ > 0`. -/
lemma continuousOn_waveF_sol {Λ r₀ : ℝ} {S : Set (ℝ × ℝ)} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hr₀ : 0 < r₀) (hX : ContinuousOn X S) (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (hr : ∀ p ∈ S, r₀ ≤ (X p).1) :
    ContinuousOn (fun p => waveF Λ (X p) (A p) (B p)) S :=
  (continuousOn_waveF Λ).comp (hX.prodMk (hA.prodMk hB))
    (fun p hp => (show (X p).1 ≠ 0 from (lt_of_lt_of_le hr₀ (hr p hp)).ne'))

/-- **Graph node GT-17** ( GT-17, L.609-624): uniqueness of
`C¹` solutions on a characteristic rectangle `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` of any size, in any of
the four quadrants at its data corner `c = (u₀, v₀)`. Two `C¹` solutions `(X_i, A_i, B_i)` of the
reduced wave system on `Q`, both with `r_i ≥ r₀ > 0`, that agree on the two edges `L` and `B` of
`Q` through `c`, coincide on `Q`. Only the wave equations are used (no constraints). -/
theorem gt17_uniqueness {Λ r₀ u₀ u₁ v₀ v₁ : ℝ} {X₁ A₁ B₁ X₂ A₂ B₂ : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hr₀ : 0 < r₀) (h₁ : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X₁ A₁ B₁)
    (h₂ : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X₂ A₂ B₂)
    (hr₁ : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X₁ p).1)
    (hr₂ : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X₂ p).1)
    (hL : ∀ v ∈ uIcc v₀ v₁, X₁ (u₀, v) = X₂ (u₀, v))
    (hB : ∀ u ∈ uIcc u₀ u₁, X₁ (u, v₀) = X₂ (u, v₀)) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, X₁ p = X₂ p := by
  set Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ with hQ
  -- degenerate rectangles are contained in an edge
  by_cases hu : u₀ = u₁
  · rintro ⟨u, v⟩ ⟨hpu, hpv⟩
    subst hu
    rw [uIcc_self, mem_singleton_iff] at hpu
    subst hpu
    exact hL v hpv
  by_cases hv : v₀ = v₁
  · rintro ⟨u, v⟩ ⟨hpu, hpv⟩
    subst hv
    rw [uIcc_self, mem_singleton_iff] at hpv
    subst hpv
    exact hB u hpu
  obtain ⟨hX₁c, hA₁c, hB₁c, hdu₁, hdv₁, hdvA₁⟩ := h₁
  obtain ⟨hX₂c, hA₂c, hB₂c, hdu₂, hdv₂, hdvA₂⟩ := h₂
  -- the nonlinearity along each solution
  set F₁ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => waveF Λ (X₁ p) (A₁ p) (B₁ p) with hF₁
  set F₂ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => waveF Λ (X₂ p) (A₂ p) (B₂ p) with hF₂
  have hF₁c : ContinuousOn F₁ Q := continuousOn_waveF_sol hr₀ hX₁c hA₁c hB₁c hr₁
  have hF₂c : ContinuousOn F₂ Q := continuousOn_waveF_sol hr₀ hX₂c hA₂c hB₂c hr₂
  -- Step 1: Schwarz–Clairaut gives `∂_u B = F`
  have hIo : (uIcc u₀ u₁).OrdConnected := ordConnected_uIcc
  have hJo : (uIcc v₀ v₁).OrdConnected := ordConnected_uIcc
  have hJnt : (uIcc v₀ v₁).Nontrivial := ⟨v₀, left_mem_uIcc, v₁, right_mem_uIcc, hv⟩
  have hduB₁ := schwarz_E3 hIo hJo hJnt hX₁c hA₁c hB₁c hF₁c hdu₁ hdv₁ hdvA₁
  have hduB₂ := schwarz_E3 hIo hJo hJnt hX₂c hA₂c hB₂c hF₂c hdu₂ hdv₂ hdvA₂
  -- Step 2: edge terms cancel (tangential derivatives)
  have hUu := uniqueDiffOn_uIcc_of_ne hu
  have hUv := uniqueDiffOn_uIcc_of_ne hv
  have hAedge : ∀ u ∈ uIcc u₀ u₁, A₁ (u, v₀) = A₂ (u, v₀) := by
    intro u hu'
    have hp : (u, v₀) ∈ Q := ⟨hu', left_mem_uIcc⟩
    have d1 := hdu₁ (u, v₀) hp
    have d2 := (hdu₂ (u, v₀) hp).congr_of_mem (f₁ := fun s => X₁ (s, v₀)) (fun s hs => hB s hs) hu'
    exact (hUu u hu').eq_deriv _ d1 d2
  have hBedge : ∀ v ∈ uIcc v₀ v₁, B₁ (u₀, v) = B₂ (u₀, v) := by
    intro v hv'
    have hp : (u₀, v) ∈ Q := ⟨left_mem_uIcc, hv'⟩
    have d1 := hdv₁ (u₀, v) hp
    have d2 := (hdv₂ (u₀, v) hp).congr_of_mem (f₁ := fun t => X₁ (u₀, t)) (fun t ht => hL t ht) hv'
    exact (hUv v hv').eq_deriv _ d1 d2
  -- Step 3: a common bound `M` and the Lipschitz constant `K_L = K (1 + M)`
  have hQc : IsCompact Q := isCompact_uIcc.prod isCompact_uIcc
  obtain ⟨C1, hC1⟩ := hQc.exists_bound_of_continuousOn hX₁c
  obtain ⟨C2, hC2⟩ := hQc.exists_bound_of_continuousOn hA₁c
  obtain ⟨C3, hC3⟩ := hQc.exists_bound_of_continuousOn hB₁c
  obtain ⟨C4, hC4⟩ := hQc.exists_bound_of_continuousOn hX₂c
  obtain ⟨C5, hC5⟩ := hQc.exists_bound_of_continuousOn hA₂c
  obtain ⟨C6, hC6⟩ := hQc.exists_bound_of_continuousOn hB₂c
  set M : ℝ := |C1| + |C2| + |C3| + |C4| + |C5| + |C6| with hM
  have hM0 : 0 ≤ M := by positivity
  have hbd : ∀ p ∈ Q, ‖X₁ p‖ ≤ M ∧ ‖A₁ p‖ ≤ M ∧ ‖B₁ p‖ ≤ M ∧
      ‖X₂ p‖ ≤ M ∧ ‖A₂ p‖ ≤ M ∧ ‖B₂ p‖ ≤ M := by
    intro p hp
    have a1 := hC1 p hp; have a2 := hC2 p hp; have a3 := hC3 p hp
    have a4 := hC4 p hp; have a5 := hC5 p hp; have a6 := hC6 p hp
    have b1 := le_abs_self C1; have b2 := le_abs_self C2; have b3 := le_abs_self C3
    have b4 := le_abs_self C4; have b5 := le_abs_self C5; have b6 := le_abs_self C6
    have c1 := abs_nonneg C1; have c2 := abs_nonneg C2; have c3 := abs_nonneg C3
    have c4 := abs_nonneg C4; have c5 := abs_nonneg C5; have c6 := abs_nonneg C6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  set K : ℝ := structK |Λ| r₀ M with hK
  have hK0 : 0 ≤ K := zero_le_one.trans (structK_facts (abs_nonneg Λ) hr₀ hM0).1
  set KL : ℝ := K * (1 + M) with hKL
  have hKL0 : 0 ≤ KL := by positivity
  -- the difference `w = |ΔX| + |ΔA| + |ΔB|`
  set w : ℝ × ℝ → ℝ := fun p => ‖X₁ p - X₂ p‖ + ‖A₁ p - A₂ p‖ + ‖B₁ p - B₂ p‖ with hw
  have hwc : ContinuousOn w Q := by
    apply ContinuousOn.add
    · apply ContinuousOn.add
      · exact (hX₁c.sub hX₂c).norm
      · exact (hA₁c.sub hA₂c).norm
    · exact (hB₁c.sub hB₂c).norm
  have hw0 : ∀ p ∈ Q, 0 ≤ w p := fun p _ => by positivity
  have hdFc : ContinuousOn (fun p => ‖F₁ p - F₂ p‖) Q := (hF₁c.sub hF₂c).norm
  have hdAc : ContinuousOn (fun p => ‖A₁ p - A₂ p‖) Q := (hA₁c.sub hA₂c).norm
  have hlip : ∀ p ∈ Q, ‖F₁ p - F₂ p‖ ≤ KL * w p := by
    intro p hp
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hbd p hp
    have h := waveF_lip (Λ := Λ) (le_refl |Λ|) hr₀ m1 m3 (hr₁ p hp) m4 m6 (hr₂ p hp)
      (A := A₁ p) (A' := A₂ p)
    have e1 : K * (1 + ‖A₁ p‖) * (‖X₁ p - X₂ p‖ + ‖B₁ p - B₂ p‖) ≤
        K * (1 + M) * (‖X₁ p - X₂ p‖ + ‖B₁ p - B₂ p‖) := by gcongr
    have e2 : K * ‖A₁ p - A₂ p‖ ≤ K * (1 + M) * ‖A₁ p - A₂ p‖ := by
      have : K * ‖A₁ p - A₂ p‖ * 1 ≤ K * ‖A₁ p - A₂ p‖ * (1 + M) := by gcongr; linarith
      linarith
    show ‖F₁ p - F₂ p‖ ≤ K * (1 + M) * (‖X₁ p - X₂ p‖ + ‖A₁ p - A₂ p‖ + ‖B₁ p - B₂ p‖)
    have e3 : K * (1 + M) * (‖X₁ p - X₂ p‖ + ‖A₁ p - A₂ p‖ + ‖B₁ p - B₂ p‖) =
        K * (1 + M) * (‖X₁ p - X₂ p‖ + ‖B₁ p - B₂ p‖) + K * (1 + M) * ‖A₁ p - A₂ p‖ := by ring
    rw [e3]
    exact h.trans (add_le_add e1 e2)
  -- Step 4: the integral inequality `w ≤ (K_L + 1)(|∫_u w| + |∫_v w|)`
  have hbound : ∀ p ∈ Q,
      w p ≤ (KL + 1) * (|∫ x in u₀..p.1, w (x, p.2)| + |∫ y in v₀..p.2, w (p.1, y)|) := by
    rintro ⟨u, v⟩ ⟨hpu, hpv⟩
    simp only
    have hsubu : uIcc u₀ u ⊆ uIcc u₀ u₁ := uIcc_subset_uIcc left_mem_uIcc hpu
    have hsubv : uIcc v₀ v ⊆ uIcc v₀ v₁ := uIcc_subset_uIcc left_mem_uIcc hpv
    -- |ΔX(u,v)| ≤ |∫_u |ΔA||
    have iX : ‖X₁ (u, v) - X₂ (u, v)‖ ≤ |∫ x in u₀..u, ‖A₁ (x, v) - A₂ (x, v)‖| := by
      have := norm_sub_le_abs_integral_norm (f := fun s => X₁ (s, v) - X₂ (s, v))
        (f' := fun s => A₁ (s, v) - A₂ (s, v)) (a := u₀) (b := u)
        (fun x hx => (((hdu₁ (x, v) ⟨hsubu hx, hpv⟩).sub (hdu₂ (x, v) ⟨hsubu hx, hpv⟩)).mono
          hsubu))
        (continuousOn_sliceU (hA₁c.sub hA₂c) hpv hsubu)
      simpa [hL v hpv] using this
    -- |ΔA(u,v)| ≤ |∫_v |ΔF||
    have iA : ‖A₁ (u, v) - A₂ (u, v)‖ ≤ |∫ y in v₀..v, ‖F₁ (u, y) - F₂ (u, y)‖| := by
      have := norm_sub_le_abs_integral_norm (f := fun t => A₁ (u, t) - A₂ (u, t))
        (f' := fun t => F₁ (u, t) - F₂ (u, t)) (a := v₀) (b := v)
        (fun y hy => (((hdvA₁ (u, y) ⟨hpu, hsubv hy⟩).sub
          (hdvA₂ (u, y) ⟨hpu, hsubv hy⟩)).mono hsubv))
        (continuousOn_sliceV (hF₁c.sub hF₂c) hpu hsubv)
      simpa [hAedge u hpu] using this
    -- |ΔB(u,v)| ≤ |∫_u |ΔF||
    have iB : ‖B₁ (u, v) - B₂ (u, v)‖ ≤ |∫ x in u₀..u, ‖F₁ (x, v) - F₂ (x, v)‖| := by
      have := norm_sub_le_abs_integral_norm (f := fun s => B₁ (s, v) - B₂ (s, v))
        (f' := fun s => F₁ (s, v) - F₂ (s, v)) (a := u₀) (b := u)
        (fun x hx => (((hduB₁ (x, v) ⟨hsubu hx, hpv⟩).sub
          (hduB₂ (x, v) ⟨hsubu hx, hpv⟩)).mono hsubu))
        (continuousOn_sliceU (hF₁c.sub hF₂c) hpv hsubu)
      simpa [hBedge v hpv] using this
    have hwu : ContinuousOn (fun x => w (x, v)) (uIcc u₀ u) := continuousOn_sliceU hwc hpv hsubu
    have hwv : ContinuousOn (fun y => w (u, y)) (uIcc v₀ v) := continuousOn_sliceV hwc hpu hsubv
    have jA : |∫ x in u₀..u, ‖A₁ (x, v) - A₂ (x, v)‖| ≤ |∫ x in u₀..u, w (x, v)| :=
      abs_integral_mono_of_le (continuousOn_sliceU hdAc hpv hsubu) hwu
        (fun x _ => norm_nonneg _)
        (fun x hx => by
          show ‖A₁ (x, v) - A₂ (x, v)‖ ≤
            ‖X₁ (x, v) - X₂ (x, v)‖ + ‖A₁ (x, v) - A₂ (x, v)‖ + ‖B₁ (x, v) - B₂ (x, v)‖
          linarith [norm_nonneg (X₁ (x, v) - X₂ (x, v)), norm_nonneg (B₁ (x, v) - B₂ (x, v))])
    have jFv : |∫ y in v₀..v, ‖F₁ (u, y) - F₂ (u, y)‖| ≤ |∫ y in v₀..v, KL * w (u, y)| :=
      abs_integral_mono_of_le (continuousOn_sliceV hdFc hpu hsubv) (hwv.const_smul KL)
        (fun y _ => norm_nonneg _) (fun y hy => hlip (u, y) ⟨hpu, hsubv hy⟩)
    have jFu : |∫ x in u₀..u, ‖F₁ (x, v) - F₂ (x, v)‖| ≤ |∫ x in u₀..u, KL * w (x, v)| :=
      abs_integral_mono_of_le (continuousOn_sliceU hdFc hpv hsubu) (hwu.const_smul KL)
        (fun x _ => norm_nonneg _) (fun x hx => hlip (x, v) ⟨hsubu hx, hpv⟩)
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hKL0] at jFv jFu
    have hsplit : w (u, v) = ‖X₁ (u, v) - X₂ (u, v)‖ + ‖A₁ (u, v) - A₂ (u, v)‖ +
        ‖B₁ (u, v) - B₂ (u, v)‖ := rfl
    have hIu := abs_nonneg (∫ x in u₀..u, w (x, v))
    have hIv := abs_nonneg (∫ y in v₀..v, w (u, y))
    have e : (KL + 1) * (|∫ x in u₀..u, w (x, v)| + |∫ y in v₀..v, w (u, y)|) =
        |∫ x in u₀..u, w (x, v)| + KL * |∫ y in v₀..v, w (u, y)| +
          KL * |∫ x in u₀..u, w (x, v)| + |∫ y in v₀..v, w (u, y)| := by ring
    rw [hsplit, e]
    linarith
  -- conclusion via the 2D Bielecki lemma
  have hzero := bielecki2D_eq_zero (by linarith : (0 : ℝ) ≤ KL + 1) hwc hw0 hbound
  intro p hp
  have h0 := hzero p hp
  have hX0 : ‖X₁ p - X₂ p‖ = 0 := by
    have := norm_nonneg (A₁ p - A₂ p); have := norm_nonneg (B₁ p - B₂ p)
    have := norm_nonneg (X₁ p - X₂ p)
    have h0' : ‖X₁ p - X₂ p‖ + ‖A₁ p - A₂ p‖ + ‖B₁ p - B₂ p‖ = 0 := h0
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hX0)

/-! ### Corollary for solutions in the frozen double-null carrier -/

lemma closure_interior_rect {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) :
    closure (interior (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)) = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ := by
  rw [interior_prod_eq, closure_prod_eq]
  unfold uIcc
  rw [interior_Icc, interior_Icc, closure_Ioo (inf_lt_sup.2 hu).ne,
    closure_Ioo (inf_lt_sup.2 hv).ne]

/-- Slice calculus for a `C²` function on a nondegenerate rectangle, in the frozen carriers
`partialU`/`partialV` (with `∂_v ∂_u f = ∂_u ∂_v f` by `DoubleNull.partialU_partialV_comm`). -/
lemma c2_slice_facts {u₀ u₁ v₀ v₁ : ℝ} {f : ℝ × ℝ → ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hf : ContDiffOn ℝ 2 f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hU : UniqueDiffOn ℝ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)) :
    ContinuousOn f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
    ContinuousOn (partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
    ContinuousOn (partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
    (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, HasDerivWithinAt (fun s => f (s, p.2))
      (partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f p) (uIcc u₀ u₁) p.1) ∧
    (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, HasDerivWithinAt (fun t => f (p.1, t))
      (partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f p) (uIcc v₀ v₁) p.2) ∧
    (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun t => partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f (p.1, t))
      (partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) (partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f) p)
      (uIcc v₀ v₁) p.2) := by
  refine ⟨hf.continuousOn,
    (DoubleNull.contDiffOn_partialU (n := 1) (hf.of_le (by norm_num)) hU).continuousOn,
    (DoubleNull.contDiffOn_partialV (n := 1) (hf.of_le (by norm_num)) hU).continuousOn,
    fun p hp => Calc.hasDerivWithinAt_slice_partialU hp.2
      (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) hp),
    fun p hp => Calc.hasDerivWithinAt_slice_partialV hp.1
      (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) hp), ?_⟩
  intro p hp
  rw [DoubleNull.partialU_partialV_comm hf hU hp (by rw [closure_interior_rect hu hv]; exact hp)]
  exact Calc.hasDerivWithinAt_slice_partialV hp.1
    (DoubleNull.differentiableWithinAt_partialU hf hU hp)

/-- A double-null solution (frozen `IsDoubleNullSolution`, `k ≥ 2`) on a nondegenerate rectangle
`Q` with `r ≥ r₀ > 0` gives a `C¹` solution of the reduced system with `X = (r, log Ω², φ)`,
`A = ∂_u X`, `B = ∂_v X` (GT-17, L.626: "𝒞² and 𝒞³ solutions are C¹ solutions"). -/
lemma isC1WaveSolution_of_doubleNull {k : ℕ} {Λ r₀ u₀ u₁ v₀ v₁ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hr₀ : 0 < r₀) (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (h : IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω2 r φ)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r p) :
    IsC1WaveSolution Λ u₀ u₁ v₀ v₁ (fun p => (r p, Real.log (Ω2 p), φ p))
      (fun p => (partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) r p,
        partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) (fun q => Real.log (Ω2 q)) p,
        partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) φ p))
      (fun p => (partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) r p,
        partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) (fun q => Real.log (Ω2 q)) p,
        partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) φ p)) := by
  obtain ⟨hk, hU, hΩc, hrc, hφc, hΩpos, heq⟩ := h
  have hω : ContDiffOn ℝ k (fun q => Real.log (Ω2 q)) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    hΩc.log (fun p hp => (hΩpos p hp).ne')
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hk2' : (2 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (show 2 ≤ k + 1 by omega)
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := c2_slice_facts hu hv (hrc.of_le hk2') hU
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := c2_slice_facts hu hv (hω.of_le hk2) hU
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := c2_slice_facts hu hv (hφc.of_le hk2) hU
  refine ⟨r1.prodMk (w1.prodMk f1), r2.prodMk (w2.prodMk f2), r3.prodMk (w3.prodMk f3),
    fun p hp => (r4 p hp).prodMk ((w4 p hp).prodMk (f4 p hp)),
    fun p hp => (r5 p hp).prodMk ((w5 p hp).prodMk (f5 p hp)), ?_⟩
  intro p hp
  refine ((r6 p hp).prodMk ((w6 p hp).prodMk (f6 p hp))).congr_deriv ?_
  obtain ⟨eφ, er, eω, -, -⟩ := heq p hp
  have hrp : 0 < r p := lt_of_lt_of_le hr₀ (hr p hp)
  have hexp : Real.exp (Real.log (Ω2 p)) = Ω2 p := Real.exp_log (hΩpos p hp)
  unfold waveF
  simp only [hexp]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; linear_combination er / 2
  · simp only; linear_combination eω / 2
  · simp only
    rw [eq_div_iff (by positivity)]
    linear_combination eφ

/-- **Graph node GT-17, frozen-carrier form** ( GT-17,
L.609-626): two double-null solutions (`IsDoubleNullSolution`, `k ≥ 2`) on a characteristic
rectangle `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (any size, any quadrant at `c = (u₀, v₀)`), both with
`r ≥ r₀ > 0`, whose `(Ω², r, φ)` agree on the edges `L = {u₀} × I_v` and `B = I_u × {v₀}`,
coincide on `Q`. -/
theorem gt17_uniqueness_doubleNull {k : ℕ} {Λ r₀ u₀ u₁ v₀ v₁ : ℝ}
    {Ω2₁ r₁ φ₁ Ω2₂ r₂ φ₂ : ℝ × ℝ → ℝ} (hr₀ : 0 < r₀)
    (h₁ : IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω2₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω2₂ r₂ φ₂)
    (hr₁ : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r₁ p)
    (hr₂ : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r₂ p)
    (hL : ∀ v ∈ uIcc v₀ v₁,
      Ω2₁ (u₀, v) = Ω2₂ (u₀, v) ∧ r₁ (u₀, v) = r₂ (u₀, v) ∧ φ₁ (u₀, v) = φ₂ (u₀, v))
    (hB : ∀ u ∈ uIcc u₀ u₁,
      Ω2₁ (u, v₀) = Ω2₂ (u, v₀) ∧ r₁ (u, v₀) = r₂ (u, v₀) ∧ φ₁ (u, v₀) = φ₂ (u, v₀)) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, Ω2₁ p = Ω2₂ p ∧ r₁ p = r₂ p ∧ φ₁ p = φ₂ p := by
  by_cases hu : u₀ = u₁
  · rintro ⟨u, v⟩ ⟨hpu, hpv⟩
    subst hu
    rw [uIcc_self, mem_singleton_iff] at hpu
    subst hpu
    exact hL v hpv
  by_cases hv : v₀ = v₁
  · rintro ⟨u, v⟩ ⟨hpu, hpv⟩
    subst hv
    rw [uIcc_self, mem_singleton_iff] at hpv
    subst hpv
    exact hB u hpu
  have hX := gt17_uniqueness hr₀ (isC1WaveSolution_of_doubleNull hr₀ hu hv h₁ hr₁)
    (isC1WaveSolution_of_doubleNull hr₀ hu hv h₂ hr₂) hr₁ hr₂
    (fun v hv' => by obtain ⟨a, b, c⟩ := hL v hv'; simp only [a, b, c])
    (fun u hu' => by obtain ⟨a, b, c⟩ := hB u hu'; simp only [a, b, c])
  intro p hp
  have e := hX p hp
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  refine ⟨?_, e1, e3⟩
  rw [← Real.exp_log (h₁.2.2.2.2.2.1 p hp), ← Real.exp_log (h₂.2.2.2.2.2.1 p hp), e2]

end Goursat
end CriticalCollapse
