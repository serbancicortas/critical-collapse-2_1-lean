module

public import CriticalCollapse.Proofs.LocRi191.StripWidth
public import CriticalCollapse.Proofs.LocRi191.Continuation

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set GtCore148 Gt10Fix169 Goursat LocRi191

/-- and L.56–60: the bare rectangle data (DR) in the
source variables (r, omega=log Omega squared, phi). All edge derivatives
are within their closed intervals; no local solution is part of the data. -/
structure RectangleData (k : ℕ) (u₁ u₂ ξ₁ ξ₂ : ℝ)
    (XB XL : ℝ → ℝ × ℝ × ℝ) : Prop where
  u_lt : u₁ < u₂
  xi_lt : ξ₁ < ξ₂
  order : 2 ≤ k
  bottom : ContDiffOn ℝ k XB (Icc u₁ u₂)
  left : ContDiffOn ℝ k XL (Icc ξ₁ ξ₂)
  radius_bottom : ContDiffOn ℝ (k+1 : ℕ) (fun u => (XB u).1) (Icc u₁ u₂)
  radius_left : ContDiffOn ℝ (k+1 : ℕ) (fun v => (XL v).1) (Icc ξ₁ ξ₂)
  ray_bottom : ∀ u ∈ Icc u₁ u₂, edgeRay (Icc u₁ u₂) XB u = 0
  ray_left : ∀ v ∈ Icc ξ₁ ξ₂, edgeRay (Icc ξ₁ ξ₂) XL v = 0
  corner : XB u₂ = XL ξ₁
  positive_bottom : ∀ u ∈ Icc u₁ u₂, 0 < (XB u).1
  positive_left : ∀ v ∈ Icc ξ₁ ξ₂, 0 < (XL v).1

/-- Graph node GT-CONT-R0: a tangential Ray
constraint restricts to every nondegenerate closed subinterval. -/
theorem gtContR0_edgeRay_restrict {I J : Set ℝ} (hIJ : I ⊆ J)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    {X : ℝ → ℝ × ℝ × ℝ} (hX : ContDiffOn ℝ 2 X J) :
    EqOn (edgeRay I X) (edgeRay J X) I := by
  have hr : ContDiffOn ℝ 2 (fun t => (X t).1) J := hX.fst
  have hrd : ContDiffOn ℝ 1 (derivWithin (fun t => (X t).1) J) J :=
    hr.derivWithin hJ (by norm_num)
  have hfirst : EqOn (derivWithin (fun t => (X t).1) I)
      (derivWithin (fun t => (X t).1) J) I := by
    intro t ht
    exact derivWithin_subset hIJ (hI t ht) (hr.differentiableOn two_ne_zero t (hIJ ht))
  have hsecond : EqOn (iteratedDerivWithin 2 (fun t => (X t).1) I)
      (iteratedDerivWithin 2 (fun t => (X t).1) J) I := by
    intro t ht
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    rw [derivWithin_congr hfirst (hfirst ht)]
    exact derivWithin_subset hIJ (hI t ht) (hrd.differentiableOn one_ne_zero t (hIJ ht))
  intro t ht
  have hw := derivWithin_subset hIJ (hI t ht) (hX.snd.fst.differentiableOn two_ne_zero t (hIJ ht))
  have hp := derivWithin_subset hIJ (hI t ht) (hX.snd.snd.differentiableOn two_ne_zero t (hIJ ht))
  simp only [edgeRay,hsecond ht,hfirst ht,hw,hp]

/-- Graph node GT-CONT-R0: compact positive DR data
have a common positive radius lower bound on both full data edges. -/
theorem gtContR0_data_gap {k : ℕ} {u₁ u₂ ξ₁ ξ₂ : ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
    (h : RectangleData k u₁ u₂ ξ₁ ξ₂ XB XL) :
    ∃ r₀ > 0, (∀ u ∈ Icc u₁ u₂, 2*r₀ ≤ (XB u).1) ∧
      (∀ v ∈ Icc ξ₁ ξ₂, 2*r₀ ≤ (XL v).1) := by
  obtain ⟨u,hu,humin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr h.u_lt.le) h.bottom.fst.continuousOn
  obtain ⟨v,hv,hvmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr h.xi_lt.le) h.left.fst.continuousOn
  refine ⟨min (XB u).1 (XL v).1 / 2, by
    exact div_pos (lt_min (h.positive_bottom u hu) (h.positive_left v hv)) (by norm_num), ?_, ?_⟩
  · intro t ht
    have hb := (min_le_left (XB u).1 (XL v).1).trans (humin ht)
    linarith
  · intro t ht
    have hb := (min_le_right (XB u).1 (XL v).1).trans (hvmin ht)
    linarith

/-- Graph node GT-CONT-R0: in any quadrant, the
bare full-edge data yield a nonzero thin strip. Its width is selected using
only the full C1 data norm, the long side and the radius gap. -/
theorem gtContR0_orientedStrip {k : ℕ} {Λ r₀ u₀ u₁ v₀ v₁ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hk : 2 ≤ k) (hr₀ : 0 < r₀)
    (hXB : ContDiffOn ℝ k XB (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k XL (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k+1 : ℕ) (fun u => (XB u).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k+1 : ℕ) (fun v => (XL v).1) (uIcc v₀ v₁))
    (hRayB : ∀ u ∈ uIcc u₀ u₁, edgeRay (uIcc u₀ u₁) XB u = 0)
    (hRayL : ∀ v ∈ uIcc v₀ v₁, edgeRay (uIcc v₀ v₁) XL v = 0)
    (hcorner : XB u₀ = XL v₀)
    (hrdata : ∀ v ∈ uIcc v₀ v₁, 2*r₀ ≤ (XL v).1) :
    ∃ uA ∈ uIcc u₀ u₁, uA ≠ u₀ ∧
      ∃ Y : ℝ × ℝ → ℝ × ℝ × ℝ,
        IsDoubleNullSolution k Λ (uIcc u₀ uA ×ˢ uIcc v₀ v₁)
          (fun p => Real.exp (Y p).2.1) (fun p => (Y p).1) (fun p => (Y p).2.2) ∧
        (∀ p ∈ uIcc u₀ uA ×ˢ uIcc v₀ v₁, r₀ ≤ (Y p).1) ∧
        (∀ v ∈ uIcc v₀ v₁, Y (u₀,v) = XL v) ∧
        (∀ u ∈ uIcc u₀ uA, Y (u,v₀) = XB u) := by
  let N := gt10DataNorm u₀ u₁ v₀ v₁ XB XL
  obtain ⟨hN,hBN,hBdN,hLN,hLdN⟩ := gt10DataNorm_facts hu hv hk hXB hXL
  let a := aStarGT10 |Λ| r₀ |v₁-v₀| N
  have ha : 0 < a := aStarGT10_pos (abs_nonneg _) hr₀ (abs_nonneg _) hN
  let t := min 1 (a / (|u₁-u₀|+1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos ha (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hta : t * (|u₁-u₀|+1) ≤ a :=
    (le_div_iff₀ (show 0 < |u₁-u₀|+1 by positivity)).mp (min_le_right _ _)
  let uA := u₀+t*(u₁-u₀)
  have hAmem : uA ∈ uIcc u₀ u₁ := by
    rcases le_total u₀ u₁ with hh | hh
    · rw [uIcc_of_le hh]
      constructor <;> dsimp [uA] <;> nlinarith
    · rw [uIcc_of_ge hh]
      constructor <;> dsimp [uA] <;> nlinarith
  have hAne : uA ≠ u₀ := by
    dsimp [uA]
    intro he
    have : t*(u₁-u₀) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact ht0.ne' h
    · exact hu (sub_eq_zero.mp h).symm
  have hsub := uIcc_subset_uIcc_left hAmem
  have hUs := uniqueDiffOn_uIcc_of_ne hAne.symm
  have hUl := uniqueDiffOn_uIcc_of_ne hu
  have hder : EqOn (derivWithin XB (uIcc u₀ uA))
      (derivWithin XB (uIcc u₀ u₁)) (uIcc u₀ uA) := by
    intro u hu'
    exact derivWithin_subset hsub (hUs u hu')
      (hXB.differentiableOn (by exact_mod_cast (by omega : k ≠ 0)) u (hsub hu'))
  have hNs : gt10DataNorm u₀ uA v₀ v₁ XB XL ≤ N :=
    gt23_dataNorm_upper (fun u hu' => hBN u (hsub hu'))
      (fun u hu' => by rw [hder hu']; exact hBdN u (hsub hu')) hLN hLdN
  have hshort : |uA-u₀| ≤ a := by
    have he : |uA-u₀| = t*|u₁-u₀| := by
      dsimp [uA]
      rw [add_sub_cancel_left,abs_mul,abs_of_pos ht0]
    rw [he]
    nlinarith
  have hB2 : ContDiffOn ℝ 2 XB (uIcc u₀ u₁) := hXB.of_le (by exact_mod_cast hk)
  obtain ⟨as,has,heq,_,hget⟩ := Gt10Fix169.gt10 hAne.symm hv hr₀ hcorner hrdata
    k hk (hXB.mono hsub) hXL (hrB.mono hsub) hrL
    (fun u hu' => (gtContR0_edgeRay_restrict hsub hUs hUl hB2 hu').trans (hRayB u (hsub hu')))
    hRayL
  have hnsmall := (gt10DataNorm_facts hAne.symm hv hk (hXB.mono hsub) hXL).1
  have hmono : a ≤ aStarGT10 |Λ| r₀ |v₁-v₀| (gt10DataNorm u₀ uA v₀ v₁ XB XL) :=
    aStarGT10_mono le_rfl (abs_nonneg _) le_rfl hr₀ le_rfl (abs_nonneg _) hNs hnsmall
  obtain ⟨Y,hY,hpos,hYL,hYB,_⟩ := hget (by rw [heq]; exact hshort.trans hmono)
  exact ⟨uA,hAmem,hAne,Y,hY,hpos,hYL,hYB⟩

end CriticalCollapse.C3xCont212
