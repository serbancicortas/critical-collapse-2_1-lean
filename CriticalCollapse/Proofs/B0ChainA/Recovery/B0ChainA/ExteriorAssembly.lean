module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio5.In51
public import CriticalCollapse.Proofs.B0ChainA.ExteriorMixed

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery
open CriticalCollapse.B0ChainA
open Set P51x289

/-- Graph node B0-IN51 (BRANCH-ZERO L.146-158): E1, order-zero E1-prime
and every E3 row from the ENTIRE transitive P53G-CONV conclusion.
The source auxiliary family and all row estimates are constructed internally.
The coefficient is enlarged before the cone to express H7 as a relative
error, and the equations identify the top mixed words on the entire exterior.
No expanded exterior-root, matching-jet or extra regularity premise is used.
This conditional route leaves the complete CONV producer to instantiate. -/
theorem b0In51_of_complete_convergence
    (n : ℕ) (hn : 4 ≤ n) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U Vstar C : ℝ, 0 < U ∧ 0 < Vstar ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
    let k : ℕ := 3
    let w := Elem.b0c n^2+1
    let χ := w/6
    let η₄ := 2*w/3
    (hP53GConv : ∀ F : ExteriorAuxiliaryFamily B V₀,
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∃ M : ℝ, 0 < M ∧
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      let K := exteriorAux uIn ε₀ V₀
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.lapse δ) K p-iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.radius δ) K p-iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.scalar δ) K p-iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse δ q)) K p-
            iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M*ε^χ)) ∧
    (∃ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior uIn V₀) ΩE rE φE ∧
      localCkLimit k uIn V₀ F.lapse ΩE ∧
      localCkLimit (k+1) uIn V₀ F.radius rE ∧
      localCkLimit k uIn V₀ F.scalar φE ∧
      localCkLimit k uIn V₀ (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ p ∈ exterior uIn V₀, |p.1|/4 ≤ rE p) ∧
      (∀ u ∈ Ico uIn 0,
        ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] φE) (u,0) = ((partialV B.domain)^[j] B.scalar) (u,0)) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] (fun p => Real.log (ΩE p))) (u,0) =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0)) ∧
        (∀ i ≤ k+1, ((partialV (exterior uIn V₀))^[i] rE) (u,0) = ((partialV B.domain)^[i] B.radius) (u,0)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
      let D := exteriorAux uIn ε V₀
      let Φ := fun p => F.scalar δ p-F.scalar ε p
      let L := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
      let R := fun p => F.radius δ p-F.radius ε p
      ∀ p ∈ D,
        (∀ j m : ℕ, j ≤ k → m ≤ k+1 →
          |((partialV D)^[j] Φ) p|+|((partialV D)^[j] L) p|+
            |((partialV D)^[m] R) p| ≤ C*ε^χ) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |Cm232.mixedV (Icc uIn (-ε)) D j Φ p| ≤ C*ε^χ*|p.1|^(η₄-1)))) →
    let c := Elem.b0c n
    let α := Elem.b0alpha n
        ∃ Ω2E rE φE : ℝ × ℝ → ℝ,
          let RExt := Set.Ico uIn 0 ×ˢ Set.Icc 0 V₀
          let lΩE : ℝ × ℝ → ℝ := fun q => Real.log (Ω2E q)
          -- (E1) C^3 extension on R_Ext (L.1845–1848)
          IsDoubleNullSolution 3 Λ RExt Ω2E rE φE ∧
          -- E1-prime is order-zero agreement only.
          (∀ u ∈ Set.Ico uIn 0,
            Ω2E (u, 0) = B.lapse (u, 0) ∧ rE (u, 0) = B.radius (u, 0) ∧ φE (u, 0) = B.scalar (u, 0)) ∧
          -- (E3) quantitative estimates `(phi on C0-)`–`(Omega on C0-)` on R_Ext (L.1849)
          (∀ p ∈ RExt,
            C⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C * |Real.log (-p.1)| ∧
            C⁻¹ * |p.1|⁻¹ ≤ |partialU RExt φE p| ∧ |partialU RExt φE p| ≤ C * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j] φE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt φE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
            |rE p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU RExt rE p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV RExt rE p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
              C * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV RExt)^[i] rE) p| ≤ C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
            |partialU RExt rE p| ≤ C ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV RExt)^[i - 1] (partialU RExt (partialV RExt rE))) p| ≤
                C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2E p ∧ Ω2E p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialU RExt Ω2E p| ≤ C * |p.1| ^ (c ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j] lΩE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt lΩE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) := by
  obtain ⟨U_A,V_A,hUA,hVA,hfamily⟩ := Prio5.exteriorAuxiliaryFamily_exists
    n 3 hn (by norm_num) Λ κ C_H hΛ hκ hCH
  obtain ⟨U_E,V_E,A,hUE,hVE,hA,hrows⟩ := Prio5.p51e3_of_full_convergence
    n 3 hn (by norm_num) Λ κ C_H hΛ hκ hCH
  let C := max A (2*A/κ)
  have hAC : A ≤ C := le_max_left _ _
  have hC : 1 ≤ C := hA.trans hAC
  have hAp : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hrel : A ≤ C*(κ/2) := by
    have hh := mul_le_mul_of_nonneg_right (le_max_right A (2*A/κ)) (show 0 ≤ κ/2 by positivity)
    have he : (2*A/κ)*(κ/2) = A := by field_simp
    exact he ▸ hh
  refine ⟨min U_A U_E,min V_A V_E,C,lt_min hUA hUE,lt_min hVA hVE,hC,?_⟩
  intro uIn V₀ huIn hu hV₀ hV B
  dsimp only
  intro hConv
  obtain ⟨F⟩ := hfamily uIn V₀ (huIn.trans (min_le_left _ _)) hu
    hV₀ (hV.trans (min_le_left _ _)) B
  obtain ⟨Ω2,r,φ,hlimit⟩ :=
    ExtOwnerC.mainPropositionExteriorRegion_convergenceAndLimitSolution_of_inputs
      3 Λ uIn V₀ ((Elem.b0c n^2+1)/6) (2*(Elem.b0c n^2+1)/3)
      B.domain B.lapse B.radius B.scalar F.lapse F.radius F.scalar (hConv F)
  obtain ⟨Ω0,r0,φ0,_hs0,_hO0,hR0,_hP0,_hL0,hpos0,_hjets0⟩ := (hConv F).2.1
  have hpos : ∀ p ∈ exterior uIn V₀, 0 < r p := by
    intro p hp
    have he := localCkLimit_unique hlimit.2.2.1 hR0 hp
    have hpa : 0 < |p.1|/4 := by have := hp.1.2; rw [abs_of_neg this]; linarith
    exact hpa.trans_le ((hpos0 p hp).trans_eq he.symm)
  have hm := exterior_mixed_words hu hV₀ hlimit.1 hpos
  have hb := (hrows uIn V₀ (huIn.trans (min_le_right _ _)) hu hV₀
    (hV.trans (min_le_right _ _)) B F Ω2 r φ hlimit).1
  simp only [exterior, add_assoc, show (1:ℝ)+1=2 by norm_num] at hb
  have widen {x s u : ℝ} (hx : |x| ≤ A*|u|^s) : |x| ≤ C*|u|^s :=
    hx.trans (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg (abs_nonneg u) s))
  have lower {x y : ℝ} (hy : 0 ≤ y) (hx : A⁻¹*y ≤ x) : C⁻¹*y ≤ x :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hAp hAC) hy).trans hx
  refine ⟨Ω2,r,φ,hlimit.1,hlimit.2.2.2.2.2.2,?_⟩
  intro p hp
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hb p hp
  refine ⟨lower (abs_nonneg _) h1.1,?_,lower (inv_nonneg.mpr (abs_nonneg _)) h2.1,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,lower (Real.rpow_nonneg (abs_nonneg _) _) ?_,?_,?_,?_,?_⟩
  · exact h1.2.trans (mul_le_mul_of_nonneg_right hAC (abs_nonneg _))
  · exact h2.2.trans (mul_le_mul_of_nonneg_right hAC (inv_nonneg.mpr (abs_nonneg _)))
  · intro j hj hj3; exact widen (h3 j hj hj3)
  · intro j hj hj3
    rw [← (hm.1 j hj hj3 p hp).1]
    exact widen (h4 j hj hj3)
  · simpa only [neg_div,sub_neg_eq_add] using widen h5
  · exact widen h6
  · have hn : 0 ≤ κ/2*|p.1|^(Elem.b0c n^2+2) := by positivity
    rw [abs_of_nonneg hn]
    calc
      _ ≤ A*|p.1|^(Elem.b0c n^2+2)*|p.1|^(2-Elem.b0alpha n) := by
        exact h7
      _ ≤ (C*(κ/2))*|p.1|^(Elem.b0c n^2+2)*|p.1|^(2-Elem.b0alpha n) := by
        gcongr
      _ = _ := by ring
  · intro i hi; exact widen (h8 i hi)
  · have hh := h9 0 (by norm_num)
    rw [hm.2.2 p hp] at hh
    simpa only [Nat.cast_zero,zero_mul,Real.rpow_zero,mul_one] using widen hh
  · intro i hi hi4
    rw [← hm.2.1 i hi hi4 p hp]
    exact widen (h9 i hi4)
  · simpa only [add_sub_cancel_right] using h10.1
  · simpa only [add_sub_cancel_right] using h10.2.trans
      (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg (abs_nonneg _) _))
  · convert widen h11 using 1 <;> congr 2 <;> ring
  · intro j hj hj3; exact widen (h12 j hj hj3)
  · intro j hj hj3
    rw [← (hm.1 j hj hj3 p hp).2]
    exact widen (h13 j hj hj3)

end CriticalCollapse.B0ChainARecovery
