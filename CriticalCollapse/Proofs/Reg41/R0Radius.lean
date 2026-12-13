module

public import CriticalCollapse.Proofs.Reg41.Bounded
public import CriticalCollapse.Proofs.Reg41.R0
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

/-!
# B0-REG41#R0-order01, clause R0.2 (`r`, `∂_V r`)

: "The pair (r, ρ := ∂_V r) solves the linear V-ODE ... Its coefficients
extend continuously to the compact rectangle. By continuous dependence, r and ∂_V r extend
continuously, jointly in (u,V)."  The argument here uses the same (Ray v) equation, in the frozen
form `∂_V(Ω̄⁻² ∂_V r) = -Ω̄⁻² r (∂_V φ)²`, and the (Q0) positive lower bound of `r` on the
rectangles: `ψ := Ω̄⁻² ∂_V r` is nonincreasing in `V`, so `∂_V r` is bounded above, so `r` is
bounded, so `∂_V ψ` is bounded, so `ψ` and `∂_V r` are bounded on each rectangle; then `r`
extends (bounded-derivative lemma), the right side of (Ray v) extends, `ψ` extends
(integration lemma) and `∂_V r = Ω̄² ψ` extends.
-/

namespace CriticalCollapse
namespace B0

open Set Filter Topology Elem

section R0Radius

variable {n : ℕ} {Λ uIn : ℝ}

/-- Upper comparison on a vertical slice: `∂_V g ≤ m` gives `g(u,V) ≤ g(u,V₁) + m (V - V₁)`. -/
theorem reg41_slice_le (hn : 1 ≤ n) (hΛ : Λ < 0) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (toUV n '' regionII n Λ uIn)) {u V1 m : ℝ} (hu : uIn ≤ u)
    (hu0 : u < 0) (hV1 : b0VC n Λ u < V1)
    (hm : ∀ V ∈ Ico V1 0, partialV (toUV n '' regionII n Λ uIn) g (u, V) ≤ m)
    {V : ℝ} (hV : V ∈ Ico V1 0) : g (u, V) ≤ g (u, V1) + m * (V - V1) := by
  have hder : ∀ t ∈ Ico V1 0, HasDerivAt (fun s => g (u, s) - m * s)
      (partialV (toUV n '' regionII n Λ uIn) g (u, t) - m) t := by
    intro t ht
    have h1 := reg41_slice_hasDerivAt hn hΛ hg hu hu0 (lt_of_lt_of_le hV1 ht.1) ht.2
    exact (h1.sub ((hasDerivAt_id' t).const_mul m)).congr_deriv (by ring)
  have hanti : AntitoneOn (fun s => g (u, s) - m * s) (Icc V1 V) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc V1 V)
    · intro t ht
      exact (hder t ⟨ht.1, lt_of_le_of_lt ht.2 hV.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hder t ⟨ht.1.le, lt_trans ht.2 hV.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t ⟨ht.1.le, lt_trans ht.2 hV.2⟩).deriv]
      linarith [hm t ⟨ht.1.le, lt_trans ht.2 hV.2⟩]
  have := hanti ⟨le_rfl, hV.1⟩ ⟨hV.1, le_rfl⟩ hV.1
  simp only at this
  linarith

/-- Lower comparison on a vertical slice: `m ≤ ∂_V g` gives `g(u,V₁) + m (V - V₁) ≤ g(u,V)`. -/
theorem reg41_slice_ge (hn : 1 ≤ n) (hΛ : Λ < 0) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (toUV n '' regionII n Λ uIn)) {u V1 m : ℝ} (hu : uIn ≤ u)
    (hu0 : u < 0) (hV1 : b0VC n Λ u < V1)
    (hm : ∀ V ∈ Ico V1 0, m ≤ partialV (toUV n '' regionII n Λ uIn) g (u, V))
    {V : ℝ} (hV : V ∈ Ico V1 0) : g (u, V1) + m * (V - V1) ≤ g (u, V) := by
  have hder : ∀ t ∈ Ico V1 0, HasDerivAt (fun s => g (u, s) - m * s)
      (partialV (toUV n '' regionII n Λ uIn) g (u, t) - m) t := by
    intro t ht
    have h1 := reg41_slice_hasDerivAt hn hΛ hg hu hu0 (lt_of_lt_of_le hV1 ht.1) ht.2
    exact (h1.sub ((hasDerivAt_id' t).const_mul m)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun s => g (u, s) - m * s) (Icc V1 V) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc V1 V)
    · intro t ht
      exact (hder t ⟨ht.1, lt_of_le_of_lt ht.2 hV.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hder t ⟨ht.1.le, lt_trans ht.2 hV.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t ⟨ht.1.le, lt_trans ht.2 hV.2⟩).deriv]
      linarith [hm t ⟨ht.1.le, lt_trans ht.2 hV.2⟩]
  have := hmono ⟨le_rfl, hV.1⟩ ⟨hV.1, le_rfl⟩ hV.1
  simp only at this
  linarith

/-- Graph node B0-REG41#R0-order01, clause R0.2: under (Q0), (Q1')
(`Reg41Inputs`), `r` and `∂_V r` (within `ℛ^II`) extend continuously from `ℛ^II` to
`ℛ^II ∪ C₀⁻` (chart `(u,V)`). -/
theorem b0Reg41R0_radius {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    ∃ r' ρ' : ℝ × ℝ → ℝ,
      ContinuousOn r' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn r' r (toUV n '' regionII n Λ uIn) ∧
      ContinuousOn ρ' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn ρ' (partialV (toUV n '' regionII n Λ uIn) r) (toUV n '' regionII n Λ uIn) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, hU, hΩc, hrc, _, hpos, heqs⟩ := h.smoothSolution 3 (by norm_num)
  obtain ⟨l', Ω2', φ', _, _, hΩ'c, hΩ'eq, hΩ'pos, _, _⟩ := b0Reg41R0_lapsePhi hn hΛ h
  obtain ⟨⟨Fφ, hFφc, hFφeq⟩, _⟩ := h.pureVExtensions 1 le_rfl (by norm_num)
  have hFφeq' : EqOn Fφ (partialV (toUV n '' regionII n Λ uIn) φ)
      (toUV n '' regionII n Λ uIn) := hFφeq
  have hrd : DifferentiableOn ℝ r (toUV n '' regionII n Λ uIn) :=
    hrc.differentiableOn (by norm_num)
  have hrV : ContDiffOn ℝ (3 : ℕ) (partialV (toUV n '' regionII n Λ uIn) r)
      (toUV n '' regionII n Λ uIn) := Calc.contDiffOn_partialV hU hrc
  have hψd : DifferentiableOn ℝ
      (fun q => (Ω2 q)⁻¹ * partialV (toUV n '' regionII n Λ uIn) r q)
      (toUV n '' regionII n Λ uIn) :=
    ((hΩc.inv fun p hp => (hpos p hp).ne').mul hrV).differentiableOn (by norm_num)
  have hψc := hψd.continuousOn
  have hrV_eq : ∀ p ∈ toUV n '' regionII n Λ uIn, partialV (toUV n '' regionII n Λ uIn) r p =
      Ω2 p * ((Ω2 p)⁻¹ * partialV (toUV n '' regionII n Λ uIn) r p) := by
    intro p hp
    rw [← mul_assoc, mul_inv_cancel₀ (hpos p hp).ne', one_mul]
  have hψV : ∀ p ∈ toUV n '' regionII n Λ uIn,
      partialV (toUV n '' regionII n Λ uIn)
        (fun q => (Ω2 q)⁻¹ * partialV (toUV n '' regionII n Λ uIn) r q) p =
        -((Ω2 p)⁻¹ * r p * partialV (toUV n '' regionII n Λ uIn) φ p ^ 2) :=
    fun p hp => (heqs p hp).2.2.2.2
  -- bounds for `∂_V r` on the rectangles
  have hb : ∀ u1 : ℝ, u1 < 0 → ∀ V1 ∈ Ioo (b0VC n Λ u1) 0, ∃ M : ℝ,
      ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, |partialV (toUV n '' regionII n Λ uIn) r p| ≤ M := by
    intro u1 hu1 V1 hV1
    by_cases hle : uIn ≤ u1
    swap
    · exact ⟨0, fun p hp => absurd (le_trans hp.1.1 hp.1.2) hle⟩
    have hVCle : ∀ u ∈ Icc uIn u1, b0VC n Λ u < V1 := fun u hu =>
      lt_of_le_of_lt ((b0VC_strictMonoOn hn1 hΛ).monotoneOn
        (show u ∈ Iio 0 from lt_of_le_of_lt hu.2 hu1) (show u1 ∈ Iio 0 from hu1) hu.2) hV1.1
    have hKbar : Icc uIn u1 ×ˢ Icc V1 0 ⊆ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn := by
      rintro ⟨u, V⟩ ⟨hu, hV⟩
      rcases lt_or_eq_of_le hV.2 with h' | h'
      · exact Or.inl (reg41_mem_R_of hn1 hΛ hu.1 (lt_of_le_of_lt hu.2 hu1)
          (lt_of_lt_of_le (hVCle u hu) hV.1) h')
      · exact Or.inr ⟨hu.1, lt_of_le_of_lt hu.2 hu1, h'⟩
    have hcomp : IsCompact (Icc uIn u1 ×ˢ Icc V1 0) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨A, hA⟩ := hcomp.exists_bound_of_continuousOn (hΩ'c.mono hKbar)
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
      ((hΩ'c.mono hKbar).inv₀ fun p _ => (hΩ'pos p).2.ne')
    obtain ⟨P, hP⟩ := hcomp.exists_bound_of_continuousOn (hFφc.mono hKbar)
    obtain ⟨c, hc0, hc⟩ := h.radiusLowerBoundOnRectangles u1 hu1 V1 hV1
    have hseg : ∀ u ∈ Icc uIn u1, ((u, V1) : ℝ × ℝ) ∈ toUV n '' regionII n Λ uIn :=
      fun u hu => reg41_mem_R_of hn1 hΛ hu.1 (lt_of_le_of_lt hu.2 hu1) (hVCle u hu) hV1.2
    obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hψc.comp (f := fun u : ℝ => ((u, V1) : ℝ × ℝ)) (Continuous.continuousOn (by fun_prop))
        hseg)
    obtain ⟨Rr, hRr⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hrd.continuousOn.comp (f := fun u : ℝ => ((u, V1) : ℝ × ℝ))
        (Continuous.continuousOn (by fun_prop)) hseg)
    have hu1mem : u1 ∈ Icc uIn u1 := ⟨hle, le_rfl⟩
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA (u1, V1) ⟨hu1mem, le_rfl, hV1.2.le⟩)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (u1, V1) ⟨hu1mem, le_rfl, hV1.2.le⟩)
    have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP (u1, V1) ⟨hu1mem, le_rfl, hV1.2.le⟩)
    have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ u1 hu1mem)
    -- pointwise facts on the rectangle
    have hK : ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, p ∈ toUV n '' regionII n Λ uIn :=
      fun p hp => product_subset_regionII hn1 hΛ hu1 hV1 hp
    have hKb : ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, p ∈ Icc uIn u1 ×ˢ Icc V1 0 :=
      fun p hp => ⟨hp.1, hp.2.1, hp.2.2.le⟩
    have hΩA : ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, Ω2 p ≤ A := by
      intro p hp
      have := hA p (hKb p hp)
      rw [hΩ'eq (hK p hp), Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have hΩB : ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, (Ω2 p)⁻¹ ≤ B := by
      intro p hp
      have := hB p (hKb p hp)
      rw [Pi.inv_apply, hΩ'eq (hK p hp), Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have hφP : ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0,
        partialV (toUV n '' regionII n Λ uIn) φ p ^ 2 ≤ P ^ 2 := by
      intro p hp
      have := hP p (hKb p hp)
      rw [hFφeq' (hK p hp), Real.norm_eq_abs] at this
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    -- slices
    have hslice : ∀ u ∈ Icc uIn u1, ∀ V ∈ Ico V1 0,
        |partialV (toUV n '' regionII n Λ uIn) r (u, V)| ≤
          A * (Q + B * (Rr + A * Q * (-V1)) * P ^ 2 * (-V1)) := by
      intro u hu V hV
      have hu0 : u < 0 := lt_of_le_of_lt hu.2 hu1
      have hmem : ∀ t ∈ Ico V1 0, ((u, t) : ℝ × ℝ) ∈ Icc uIn u1 ×ˢ Ico V1 0 :=
        fun t ht => ⟨hu, ht⟩
      -- ψ is nonincreasing in V
      have hψle : ∀ t ∈ Ico V1 0,
          (Ω2 (u, t))⁻¹ * partialV (toUV n '' regionII n Λ uIn) r (u, t) ≤ Q := by
        intro t ht
        have h1 := reg41_slice_le hn1 hΛ hψd hu.1 hu0 (hVCle u hu) (m := 0)
          (fun s hs => by
            rw [hψV _ (hK _ (hmem s hs))]
            have hr0 : 0 < r (u, s) := lt_of_lt_of_le hc0 (hc _ (hmem s hs))
            have hΩi : 0 < (Ω2 (u, s))⁻¹ := inv_pos.2 (hpos _ (hK _ (hmem s hs)))
            have := mul_nonneg (mul_pos hΩi hr0).le
              (sq_nonneg (partialV (toUV n '' regionII n Λ uIn) φ (u, s)))
            linarith) ht
        have h2 : (Ω2 (u, V1))⁻¹ * partialV (toUV n '' regionII n Λ uIn) r (u, V1) ≤ Q :=
          (le_abs_self _).trans (hQ u hu)
        simp only [zero_mul, add_zero] at h1
        linarith
      -- ∂_V r ≤ A Q
      have hrVle : ∀ t ∈ Ico V1 0, partialV (toUV n '' regionII n Λ uIn) r (u, t) ≤ A * Q := by
        intro t ht
        have hΩp := hpos _ (hK _ (hmem t ht))
        rw [hrV_eq _ (hK _ (hmem t ht))]
        calc Ω2 (u, t) * ((Ω2 (u, t))⁻¹ * partialV (toUV n '' regionII n Λ uIn) r (u, t))
            ≤ Ω2 (u, t) * Q := mul_le_mul_of_nonneg_left (hψle t ht) hΩp.le
          _ ≤ A * Q := mul_le_mul_of_nonneg_right (hΩA _ (hmem t ht)) hQ0
      -- r is bounded above
      have hrle : ∀ t ∈ Ico V1 0, r (u, t) ≤ Rr + A * Q * (-V1) := by
        intro t ht
        have h1 := reg41_slice_le hn1 hΛ hrd hu.1 hu0 (hVCle u hu) hrVle ht
        have h2 : r (u, V1) ≤ Rr := (le_abs_self _).trans (hRr u hu)
        have h3 : A * Q * (t - V1) ≤ A * Q * (-V1) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.2]) (mul_nonneg hA0 hQ0)
        linarith
      -- ∂_V ψ is bounded below
      have hψVge : ∀ t ∈ Ico V1 0, -(B * (Rr + A * Q * (-V1)) * P ^ 2) ≤
          partialV (toUV n '' regionII n Λ uIn)
            (fun q => (Ω2 q)⁻¹ * partialV (toUV n '' regionII n Λ uIn) r q) (u, t) := by
        intro t ht
        rw [hψV _ (hK _ (hmem t ht))]
        have hr0 : 0 < r (u, t) := lt_of_lt_of_le hc0 (hc _ (hmem t ht))
        have hΩi : 0 < (Ω2 (u, t))⁻¹ := inv_pos.2 (hpos _ (hK _ (hmem t ht)))
        have h1 : (Ω2 (u, t))⁻¹ * r (u, t) ≤ B * (Rr + A * Q * (-V1)) :=
          mul_le_mul (hΩB _ (hmem t ht)) (hrle t ht) hr0.le hB0
        have h2 := mul_le_mul h1 (hφP _ (hmem t ht)) (sq_nonneg _)
          (mul_nonneg hB0 (hr0.le.trans (hrle t ht)))
        linarith
      have hψge := reg41_slice_ge hn1 hΛ hψd hu.1 hu0 (hVCle u hu) hψVge hV
      have hQ1 : |(Ω2 (u, V1))⁻¹ * partialV (toUV n '' regionII n Λ uIn) r (u, V1)| ≤ Q := hQ u hu
      have hψ1 : -Q ≤ (Ω2 (u, V1))⁻¹ * partialV (toUV n '' regionII n Λ uIn) r (u, V1) := by
        have := neg_abs_le ((Ω2 (u, V1))⁻¹ * partialV (toUV n '' regionII n Λ uIn) r (u, V1))
        linarith
      have hD0 : 0 ≤ B * (Rr + A * Q * (-V1)) * P ^ 2 := by
        have hr0 : 0 < r (u, V) := lt_of_lt_of_le hc0 (hc _ (hmem V hV))
        exact mul_nonneg (mul_nonneg hB0 (hr0.le.trans (hrle V hV))) (sq_nonneg _)
      have h4 : B * (Rr + A * Q * (-V1)) * P ^ 2 * (V - V1) ≤
          B * (Rr + A * Q * (-V1)) * P ^ 2 * (-V1) :=
        mul_le_mul_of_nonneg_left (by linarith [hV.2]) hD0
      have hψabs : |(Ω2 (u, V))⁻¹ * partialV (toUV n '' regionII n Λ uIn) r (u, V)| ≤
          Q + B * (Rr + A * Q * (-V1)) * P ^ 2 * (-V1) := by
        have hup := hψle V hV
        rw [abs_le]
        constructor
        · linarith
        · have : 0 ≤ B * (Rr + A * Q * (-V1)) * P ^ 2 * (-V1) :=
            mul_nonneg hD0 (by linarith [hV1.2])
          linarith
      have hΩp := hpos _ (hK _ (hmem V hV))
      rw [hrV_eq _ (hK _ (hmem V hV)), abs_mul, abs_of_pos hΩp]
      exact mul_le_mul (hΩA _ (hmem V hV)) hψabs (abs_nonneg _) hA0
    exact ⟨_, fun p hp => hslice p.1 hp.1 p.2 hp.2⟩
  obtain ⟨r', hr'c, hr'eq⟩ := reg41_extend_of_boundedPartialV hn1 hΛ hrd hb
  have hHc : ContinuousOn (fun q => -((Ω2' q)⁻¹ * r' q * Fφ q ^ 2))
      (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) :=
    (((hΩ'c.inv₀ fun p _ => (hΩ'pos p).2.ne').mul hr'c).mul (hFφc.pow 2)).neg
  have hHeq : EqOn (fun q => -((Ω2' q)⁻¹ * r' q * Fφ q ^ 2))
      (partialV (toUV n '' regionII n Λ uIn)
        (fun q => (Ω2 q)⁻¹ * partialV (toUV n '' regionII n Λ uIn) r q))
      (toUV n '' regionII n Λ uIn) := by
    intro p hp
    simp only
    rw [hψV p hp, hΩ'eq hp, hr'eq hp, hFφeq' hp]
  obtain ⟨ψ', hψ'c, hψ'eq⟩ := reg41_extend_of_partialV hn1 hΛ hψd hHc hHeq
  refine ⟨r', fun q => Ω2' q * ψ' q, hr'c, hr'eq, hΩ'c.mul hψ'c, fun p hp => ?_⟩
  simp only
  rw [hΩ'eq hp, hψ'eq hp, ← hrV_eq p hp]

end R0Radius

end B0
end CriticalCollapse
