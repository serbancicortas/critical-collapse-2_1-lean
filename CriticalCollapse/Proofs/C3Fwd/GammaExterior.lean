module

public import CriticalCollapse.Proofs.MgEndA.GammaExterior

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Elem

/-- Graph node P:future-non-collapsing-proposition#gamma-background-exterior
(manuscript L2358), relative-error algebra. The null-cone trace and the
relative exterior variation give both source expansions on the same strip. -/
theorem mgApp_gammaExterior_of_trace_and_variation {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 B K : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (huSmall : |uIn| ≤ 1)
    (hV0 : 0 < V0) (hB : 0 < B) (hK : 0 < K) (Γ : ℝ × ℝ → ℝ)
    (hΓ : ∀ u ∈ Ico uIn 0, 0 < Γ (u,0))
    (hTrace : ∀ u ∈ Ico uIn 0,
      |Γ (u,0) - 4*(b0c n^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)| ≤
        B*(|4*(b0c n^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)| * |u|^(2-b0alpha n)))
    (hVariation : ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0,
      |Γ (u,V) / Γ (u,0) - 1| ≤ K*V*|u|^(b0c n^2+1)) :
    ∃ CG > 0, ∃ e0 e1 : ℝ × ℝ → ℝ,
      ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0,
        Γ (u,V) = Γ (u,0)*(1+e0 (u,V)) ∧
        |e0 (u,V)| ≤ CG*V*|u|^(b0c n^2+1) ∧
        Γ (u,V) = (4*(b0c n^2+2)/|Λ|)*|u|^(-2:ℝ)*(1+e1 (u,V)) ∧
        |e1 (u,V)| ≤ CG*|u|^(2-b0alpha n) := by
  let base := fun u : ℝ => 4*(b0c n^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)
  let CG := K+B+K*V0+K*V0*B
  let eB := fun u : ℝ => (Γ (u,0)-base u)/base u
  let e0 : ℝ × ℝ → ℝ := fun p => Γ p/Γ (p.1,0)-1
  let e1 : ℝ × ℝ → ℝ := fun p => eB p.1+e0 p+eB p.1*e0 p
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hCG : 0 < CG := by dsimp only [CG]; positivity
  have hKCG : K ≤ CG := by
    dsimp only [CG]
    linarith only [hB, show 0 ≤ K*V0 by positivity, show 0 ≤ K*V0*B by positivity]
  refine ⟨CG,hCG,e0,e1,?_⟩
  intro u hu V hV
  have hVn : 0 ≤ V := hV.1
  have hVV : V ≤ V0 := hV.2
  have hu0 : 0 < |u| := abs_pos.mpr hu.2.ne
  have hu1 : |u| ≤ 1 := calc
    |u| ≤ |uIn| := by rw [abs_of_neg hu.2,abs_of_neg huIn]; linarith [hu.1]
    _ ≤ 1 := huSmall
  have hb : 0 < base u := by dsimp only [base]; positivity
  have hE0 : |e0 (u,V)| ≤ K*V*|u|^(b0c n^2+1) := hVariation u hu V hV
  have hEb : |eB u| ≤ B*|u|^(2-b0alpha n) := by
    dsimp only [eB]
    rw [abs_div,div_le_iff₀ (abs_pos.mpr hb.ne')]
    convert hTrace u hu using 1
    ring
  have hIdent : Γ (u,V) = Γ (u,0)*(1+e0 (u,V)) := by
    dsimp only [e0]
    field_simp [(hΓ u hu).ne']
    ring
  have hbEq : Γ (u,0) = base u * (1+eB u) := by
    dsimp only [eB]
    field_simp [hb.ne']
    ring
  have hpow : |u|^(b0c n^2+1) ≤ |u|^(2-b0alpha n) := by
    apply Real.rpow_le_rpow_of_exponent_ge hu0 hu1
    linarith [(b0Par_two_sub_alpha n hn).2.2,sq_nonneg (b0c n)]
  have hpow1 : |u|^(b0c n^2+1) ≤ 1 := Real.rpow_le_one hu0.le hu1 (by positivity)
  have hE0β : |e0 (u,V)| ≤ K*V0*|u|^(2-b0alpha n) := hE0.trans (by gcongr)
  have hE01 : |e0 (u,V)| ≤ K*V0 := hE0.trans (by
    calc
      _ ≤ K*V0*1 := by gcongr
      _ = K*V0 := mul_one _)
  refine ⟨hIdent,hE0.trans (by gcongr),?_,?_⟩
  · rw [hIdent,hbEq]
    dsimp only [e1,base]
    rw [div_eq_mul_inv]
    ring
  · change |eB u+e0 (u,V)+eB u*e0 (u,V)| ≤ _
    calc
      _ ≤ |eB u|+|e0 (u,V)|+|eB u| *|e0 (u,V)| := by
        calc
          _ ≤ |eB u+e0 (u,V)|+|eB u*e0 (u,V)| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul]; gcongr; exact abs_add_le _ _
      _ ≤ B*|u|^(2-b0alpha n)+K*V0*|u|^(2-b0alpha n)+
          (B*|u|^(2-b0alpha n))*(K*V0) := by gcongr
      _ ≤ CG*|u|^(2-b0alpha n) := by
        dsimp only [CG]
        nlinarith [Real.rpow_nonneg hu0.le (2-b0alpha n)]

end CriticalCollapse.C3Fwd
