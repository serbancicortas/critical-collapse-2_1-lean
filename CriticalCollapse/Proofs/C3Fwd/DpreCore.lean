module

public import CriticalCollapse.Proofs.C3Fwd.PreliminaryNormal
public import CriticalCollapse.Proofs.C3Fwd.ForcingAssembly

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, analytic core of D1–D3 and DF
(P52-GAPS L190–204): all four estimates for genuine solutions on their
common rectangle follow from the preliminary auxiliary scales, scalar
scales, incoming radius matching and A1d–A2d. In particular none of
D1–D3, a relative-difference bound, a commuted equation, or a forcing
bound is assumed. This helper still requires the source-family
instantiation of its auxiliary and scalar bounds. -/
theorem p53gDpre_on_common_rectangle (k : ℕ) (Λ B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ a ε T χ w η₁ η₂ : ℝ,
      0 < ε → ε < -a → |a| ≤ 1 → 0 < T → T ≤ 1 → 0 ≤ w →
      η₁ ≤ η₂ → η₂ ≤ w+η₁ →
      ∀ Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ,
      let D := Icc a (-ε) ×ˢ Icc 0 T
      IsDoubleNullSolution k Λ D Ωδ rδ φδ →
      IsDoubleNullSolution k Λ D Ωε rε φε →
      (∀ u ∈ Icc a (-ε), ∀ j ≤ k,
        ((partialV D)^[j] (fun p => rδ p-rε p)) (u,0)=0) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
        (Ωδ (u,V) ≤ B*|u|^(w-1) ∧ Ωε (u,V) ≤ B*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j+1 ≤ k →
          |((partialV D)^[j] (fun p => Real.log (Ωδ p))) (u,V)| ≤ B*|u|^((j:ℝ)*w) ∧
          |((partialV D)^[j] (fun p => Real.log (Ωε p))) (u,V)| ≤ B*|u|^((j:ℝ)*w)) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |((partialV D)^[j] Ωε) (u,V)| ≤ B*|u|^((j:ℝ)*w+(w-1)) ∧
          |((partialV D)^[j] rδ) (u,V)| ≤ B*|u|^((j:ℝ)*w+1))) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
        |u|/4 ≤ rδ (u,V) ∧ |u|/4 ≤ rε (u,V) ∧
        (∀ j ≤ k,
          |((partialV D)^[j] rδ) (u,V)| ≤ B*|u|^((j:ℝ)*w+1) ∧
          |((partialV D)^[j] rε) (u,V)| ≤ B*|u|^((j:ℝ)*w+1)) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |partialU D ((partialV D)^[j] rδ) (u,V)| ≤ B*|u|^((j:ℝ)*w) ∧
          |partialU D ((partialV D)^[j] rε) (u,V)| ≤ B*|u|^((j:ℝ)*w)) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |((partialV D)^[j+1] φε) (u,V)| ≤ B*|u|^(((j:ℝ)+1)*w) ∧
          |partialU D ((partialV D)^[j] φε) (u,V)| ≤ B*|u|^((j:ℝ)*w-1))) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, j+1 ≤ k →
        |((partialV D)^[j+1] (fun p => rδ p-rε p)) (u,V)| ≤
          ε^χ*V*|u|^(((j:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[j] (fun p => Real.log (Ωδ p)-Real.log (Ωε p))) (u,V)| ≤
          ε^χ*V*|u|^((j:ℝ)*w+η₂)) →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i] (fun p => rδ p-rε p)) (u,V)| ≤
          C*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] (fun p => Ωδ p-Ωε p)) (u,V)| ≤
          C*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
        |Cm232.mixedV (Icc a (-ε)) D i (fun p => rδ p-rε p) (u,V)| ≤
          C*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
        |((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) (u,V)| ≤
          C*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1) := by
  obtain ⟨P,hP,hpre⟩ := p53gDpre_preliminary_normal k Λ B hB
  let B₀ := B+P
  have hB₀ : 1 ≤ B₀ := by dsimp [B₀]; linarith
  have hBP : B ≤ B₀ := by dsimp [B₀]; linarith
  have hPP : P ≤ B₀ := by dsimp [B₀]; linarith
  obtain ⟨F,hF,hforce⟩ := p53gDpre_forcing_from_radius_bounds k B₀ hB₀
  let C := max P F
  have hC : 1 ≤ C := hP.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro a ε T χ w η₁ η₂ hε hεa ha1 hT hT1 hw hη₁₂ hη₂ Ωδ rδ φδ Ωε rε φε
  dsimp only
  intro hsδ hsε hzero hAux hOther hboot
  have hpreAll := hpre a ε T χ w η₁ η₂ hε hεa ha1 hT hT1 hη₂
    Ωδ rδ φδ Ωε rε φε hsδ hsε hzero hAux hboot
  intro u hu V hV i hi
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let R := fun p => rδ p-rε p
  have hab : a < -ε := by linarith
  have hu0 : u < 0 := by linarith [hu.2]
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hx1 : |u| ≤ 1 := by
    have ha0 : a < 0 := by linarith
    rw [abs_of_neg ha0] at ha1
    rw [abs_of_neg hu0]
    linarith [hu.1]
  have hV0 : 0 ≤ V := hV.1
  have hV1 : V ≤ 1 := hV.2.trans hT1
  have hD : UniqueDiffOn ℝ D := hsδ.2.1
  have hcl : D ⊆ closure (interior D) :=
    Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,left_mem_Icc.mpr hab.le,-ε,right_mem_Icc.mpr hab.le,hab.ne⟩
      ⟨0,left_mem_Icc.mpr hT.le,T,right_mem_Icc.mpr hT.le,hT.ne⟩
  have hrδ := hsδ.2.2.2.1
  have hrε := hsε.2.2.2.1
  have hpδ : ∀ p ∈ D, 0 < rδ p := by
    intro p hp
    have hp0 : p.1 < 0 := by linarith [hp.1.2]
    exact (div_pos (abs_pos.mpr hp0.ne) (by norm_num)).trans_le (hOther p.1 hp.1 p.2 hp.2).1
  have hpε : ∀ p ∈ D, 0 < rε p := by
    intro p hp
    have hp0 : p.1 < 0 := by linarith [hp.1.2]
    exact (div_pos (abs_pos.mpr hp0.ne) (by norm_num)).trans_le (hOther p.1 hp.1 p.2 hp.2).2.1
  have absorb (p q : ℝ) (hpq : p ≤ q) :
      ε^χ*V^2*|u|^q ≤ ε^χ*V*|u|^p := by
    have hv : V^2 ≤ V := by nlinarith
    have hp := Real.rpow_le_rpow_of_exponent_ge hx hx1 hpq
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hp (by positivity) (by positivity)
  have absorbP (p q : ℝ) (hpq : p ≤ q) :
      P*ε^χ*V^2*|u|^q ≤ B₀*ε^χ*V*|u|^p := by
    calc
      _ = P*(ε^χ*V^2*|u|^q) := by ring
      _ ≤ P*(ε^χ*V*|u|^p) := mul_le_mul_of_nonneg_left (absorb p q hpq) (by linarith)
      _ = P*ε^χ*V*|u|^p := by ring
      _ ≤ _ := by gcongr
  have hdR : ∀ j ≤ k,
      |((partialV D)^[j] rδ) (u,V)-((partialV D)^[j] rε) (u,V)| ≤
        B₀*ε^χ*V*|u|^((j:ℝ)*w+1+η₁) := by
    intro j hj
    have he := Cm232.normal_sub hD j
      (hrδ.of_le (by exact_mod_cast (hj.trans (Nat.le_succ k))))
      (hrε.of_le (by exact_mod_cast (hj.trans (Nat.le_succ k)))) (x := (u,V)) ⟨hu,hV⟩
    by_cases hj0 : j=0
    · subst j
      have hh := (hpreAll u hu V hV 0 (by have := hsδ.1; omega)).1
      rw [he] at hh
      dsimp only at hh
      simp only [Nat.cast_zero,zero_mul,zero_add,one_mul] at hh ⊢
      exact hh.trans (absorbP (1+η₁) (w+1+η₁) (by linarith))
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hh := (hboot u hu V hV j hj).1
      rw [he] at hh
      dsimp only at hh
      exact hh.trans (by
        simp only [Nat.cast_succ]
        have hW : 0 ≤ ε^χ*V*|u|^(((j:ℝ)+1)*w+1+η₁) := by positivity
        nlinarith)
  have hdU : ∀ j ≤ k-1,
      |partialU D ((partialV D)^[j] rδ) (u,V)-partialU D ((partialV D)^[j] rε) (u,V)| ≤
        B₀*ε^χ*V*|u|^((j:ℝ)*w+η₁) := by
    intro j hj
    have hjk : j+1 ≤ k := by have := hsδ.1; omega
    have hh := (hpreAll u hu V hV j hjk).2.2
    rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hD
      ((hrδ.sub hrε).of_le (by exact_mod_cast (show j+1 ≤ k+1 by omega))) ⟨hu,hV⟩] at hh
    have he := Cm232.normal_sub hD j
      (hrδ.of_le (by exact_mod_cast (show j ≤ k+1 by omega)))
      (hrε.of_le (by exact_mod_cast (show j ≤ k+1 by omega)))
    rw [Calc.partialU_congr he ⟨hu,hV⟩] at hh
    rw [DoubleNull.partialU_sub (hD (u,V) ⟨hu,hV⟩)
      ((Calc.contDiffOn_iterate_partialV hD j 1
        (hrδ.of_le (by exact_mod_cast (show 1+j ≤ k+1 by omega)))).differentiableOn one_ne_zero _ ⟨hu,hV⟩)
      ((Calc.contDiffOn_iterate_partialV hD j 1
        (hrε.of_le (by exact_mod_cast (show 1+j ≤ k+1 by omega)))).differentiableOn one_ne_zero _ ⟨hu,hV⟩)] at hh
    exact hh.trans (absorbP ((j:ℝ)*w+η₁) (((j:ℝ)+1)*w+η₂) (by linarith))
  have hdf := hforce D hD hcl rδ rε φε hrδ hrε hsε.2.2.2.2.1 hpδ hpε
    (Icc 0 T) (uniqueDiffOn_Icc hT) u V |u| ε χ w η₁
    (fun v hv => ⟨hu,hv⟩) hV hx hε hV0
    (hOther u hu V hV).1 (hOther u hu V hV).2.1
    (fun j hj => ((hOther u hu V hV).2.2.1 j hj).1.trans (by gcongr))
    (fun j hj => ((hOther u hu V hV).2.2.1 j hj).2.trans (by gcongr)) hdR
    (fun j hj => ((hOther u hu V hV).2.2.2.1 j (by have := hsδ.1; omega)).1.trans (by gcongr))
    (fun j hj => ((hOther u hu V hV).2.2.2.1 j (by have := hsδ.1; omega)).2.trans (by gcongr)) hdU
    (fun j hj => ((hOther u hu V hV).2.2.2.2 j hj).1.trans (by gcongr))
    (fun j hj => ((hOther u hu V hV).2.2.2.2 j hj).2.trans (by gcongr)) i hi
  obtain ⟨h1,h2,h3⟩ := hpreAll u hu V hV i hi
  refine ⟨h1.trans ?_,h2.trans ?_,h3.trans ?_,hdf.trans ?_⟩ <;>
    gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _

end CriticalCollapse.C3Fwd
