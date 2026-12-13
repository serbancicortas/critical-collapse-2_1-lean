module

public import CriticalCollapse.Proofs.RiiOwnerB.GraphExtension
public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
public import CriticalCollapse.Section4.ConeC0Minus

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set Filter Topology DoubleNull

/-- Graph node RII-C0B (RII-MAIN-GAPS §5.2): the source C0 bounds on the outgoing
and mixed radius derivatives construct compatible joint continuous extensions
of r and du-r throughout C0-minus. No collar or gluing premise is required. -/
theorem radius_continuous_extensions {n : ℕ} (hn : 4 ≤ n) {c Λ uIn C : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hC : 0 ≤ C) {R : ℝ × ℝ → ℝ}
    (hR : ContDiffOn ℝ 2 R (regionIIV n c Λ uIn))
    (hbounds : ∀ p ∈ regionIIV n c Λ uIn,
      |partialV (regionIIV n c Λ uIn) R p| ≤
        C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R) p| ≤
        C * |p.1| ^ (c ^ 2 + 1)) :
    ∃ R₀ U₀ : ℝ × ℝ → ℝ,
      ContinuousOn R₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn R₀ R (regionIIV n c Λ uIn) ∧
      ContinuousOn U₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn U₀ (partialU (regionIIV n c Λ uIn) R) (regionIIV n c Λ uIn) := by
  let P := regionIIV n c Λ uIn
  let S := Ico uIn (0 : ℝ)
  let b : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
  obtain ⟨K, hK, hKb⟩ := SmallB151.VC_eq_neg n (by omega) c hc Λ hΛ
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  have hbeq : b = fun u => -(K * |u| ^ (2 - alphaC c)) := funext hKb
  have hb : ContinuousOn b S := by
    rw [hbeq]
    exact (SmallB151.continuous_negPow hβ.1.le).continuousOn
  have hbneg : ∀ u ∈ S, b u < 0 := by
    intro u hu
    rw [hbeq]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _))
  let M := K * |uIn| ^ (2 - alphaC c)
  have hbM : ∀ u ∈ S, |b u| ≤ M := by
    intro u hu
    rw [hbeq, abs_neg, abs_of_nonneg (by positivity : 0 ≤ K * |u| ^ (2 - alphaC c))]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.rpow_le_rpow (abs_nonneg _) _ hβ.1.le
    rw [abs_of_neg hu.2, abs_of_neg (hu.1.trans_lt hu.2)]
    linarith [hu.1]
  have hPeq : P = {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0} := by
    ext p
    rw [SmallB151.regionIIV_iff (by omega : 1 ≤ n)]
    change (uIn ≤ p.1 ∧ p.1 < 0 ∧ b p.1 ≤ p.2 ∧ p.2 < 0) ↔
      ((uIn ≤ p.1 ∧ p.1 < 0) ∧ b p.1 ≤ p.2 ∧ p.2 < 0)
    tauto
  have hQeq : P ∪ coneC0Minus uIn = {p | p.1 ∈ S ∧ p.2 ∈ Icc (b p.1) 0} := by
    rw [hPeq]
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1, hp.2.1, hp.2.2.le⟩
      · exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2.symm ▸ (hbneg p.1 ⟨hp.1, hp.2.1⟩).le, hp.2.2.le⟩
    · rintro ⟨hu, hV⟩
      rcases lt_or_eq_of_le hV.2 with hv | hv
      · exact Or.inl ⟨hu, hV.1, hv⟩
      · exact Or.inr ⟨hu.1, hu.2, hv⟩
  have hD := regionIIV_calculus hn hc hΛ (uIn := uIn)
  have hU : ContDiffOn ℝ 1 (partialU P R) P := contDiffOn_partialU hR hD.1
  have hUcont := hU.continuousOn
  have hRcont := hR.continuousOn
  have hslice {F : ℝ × ℝ → ℝ} (hF : DifferentiableOn ℝ F P)
      (u : ℝ) (hu : u ∈ S) (V : ℝ) (hV : V ∈ Ico (b u) 0) :
      HasDerivWithinAt (fun W => F (u, W)) (partialV P F (u, V)) (Ico (b u) 0) V := by
    have hmap : MapsTo (fun W => (u, W)) (Ico (b u) 0) P := by
      intro W hW; rw [hPeq]; exact ⟨hu, hW⟩
    have H := (hF _ (hmap hV)).hasFDerivWithinAt.comp_hasDerivWithinAt V
      ((hasDerivAt_const V u).prodMk (hasDerivAt_id V)).hasDerivWithinAt hmap
    simpa only [Function.comp_def, partialV] using H
  have hboundR : ∀ p ∈ P,
      |partialV P R p| ≤ C * (|uIn| ^ (c ^ 2 + 2) + M ^ (2 * (n : ℝ) - 1)) := by
    intro p hp
    have hp' : p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0 := by
      have hh := hp
      rw [hPeq] at hh
      exact hh
    have hx : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hp'.1.2, abs_of_neg (hp'.1.1.trans_lt hp'.1.2)]
      linarith [hp'.1.1]
    have hV : |p.2| ≤ M := by
      have hh := hbM p.1 hp'.1
      rw [abs_of_neg hp'.2.2, abs_of_neg (hbneg p.1 hp'.1)] at *
      linarith [hp'.2.1]
    exact (hbounds p hp).1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (Real.rpow_le_rpow (abs_nonneg _) hx (by positivity))
        (Real.rpow_le_rpow (abs_nonneg _) hV (by
          have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
          linarith))) hC)
  have hboundU : ∀ p ∈ P,
      |partialV P (partialU P R) p| ≤ C * |uIn| ^ (c ^ 2 + 1) := by
    intro p hp
    rw [← partialU_partialV_comm hR hD.1 hp (hD.2 hp)]
    have hp' := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    apply (hbounds p hp).2.trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
    rw [abs_of_neg hp'.2.1, abs_of_neg (hp'.1.trans_lt hp'.2.1)]
    linarith [hp'.1]
  obtain ⟨R₀, hR₀, eR₀⟩ := graphExtension_of_derivative_bound hb hbneg hbM (by positivity)
    (by rwa [← hPeq]) (hslice (hR.differentiableOn (by norm_num)))
    (fun p hu hV => hboundR p (by rw [hPeq]; exact ⟨hu, hV⟩))
  obtain ⟨U₀, hU₀, eU₀⟩ := graphExtension_of_derivative_bound hb hbneg hbM (by positivity)
    (by rwa [← hPeq]) (hslice (hU.differentiableOn (by norm_num)))
    (fun p hu hV => hboundU p (by rw [hPeq]; exact ⟨hu, hV⟩))
  exact ⟨R₀, U₀, hQeq ▸ hR₀, (by simpa only [← hPeq] using eR₀),
    hQeq ▸ hU₀, (by simpa only [← hPeq] using eU₀)⟩

end CriticalCollapse.RiiOwnerB
