module

public import CriticalCollapse.Proofs.P51x289.Rows
public import CriticalCollapse.Proofs.P51x289.Mix

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- Graph node P51E3 (P51-E3-ROWS L51–81, L255–268; Corr-6,7):
H1–H13 with a common constant and the actual continuous top mixed slice
derivatives. The source U_r and V_E are explicit. Constants precede u_in,
width, fields and the five open predecessor conclusions; no background-
or point-dependent constant is chosen. The source solution premise is E1.
Each named row premise is precisely its indicated predecessor's conclusion. -/
theorem p51e3_of_inputs (n k : ℕ) (Λ κ C_H U Vstar C_P C_B K₉ K₁₁ K₁₃ : ℝ)
    (K₄ : ℕ → ℝ) (hC_H : 1 ≤ C_H) (hU : 0 < U)
    (hVstar : 0 < Vstar) (hC_P : 0 < C_P) (hC_B : 1 ≤ C_B) :
    ∃ U_E V_E C : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ C ∧
      U_E = min U (min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1))))) ∧
      V_E = min Vstar (Real.log 2/(2*C_H*C_P)) ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U_E → uIn < 0 → 0 < V₀ → V₀ ≤ V_E →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
    IsDoubleNullSolution k Λ D Ω2 r φ →
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |r p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w))) →
    (hP51E3H4 : ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |Cm232.mixedV I D j φ p| ≤ K₄ j*|p.1|^((j:ℝ)*w-1)) →
    (hP51E3H9 : ∀ p ∈ D, ∀ i : ℕ, i ≤ k+1 →
      |Cm232.mixedV I D i r p| ≤ K₉*|p.1|^((i:ℝ)*w)) →
    (hP51E3H11 : ∀ p ∈ D,
      |partialU D Ω2 p| ≤ K₁₁*|p.1|^(w-2)) →
    (hP51E3H13 : ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ K₁₃*|p.1|^((j:ℝ)*w-1)) →
    (∀ p ∈ D,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) ∧
    (∀ p ∈ D,
      HasDerivWithinAt (fun u => ((partialV D)^[k] φ) (u,p.2))
        (((partialV D)^[k-1] (Ode4.bn08PhiSource D r φ)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV D)^[k] (fun q => Real.log (Ω2 q))) (u,p.2))
        (((partialV D)^[k-1] (Ode4.bn08LogSource Λ D Ω2 φ)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV D)^[k+1] r) (u,p.2))
        (((partialV D)^[k] (Ode4.bn08RadiusSource Λ Ω2 r)) p) I p.1) ∧
    ContinuousOn ((partialV D)^[k-1] (Ode4.bn08PhiSource D r φ)) D ∧
    ContinuousOn ((partialV D)^[k-1] (Ode4.bn08LogSource Λ D Ω2 φ)) D ∧
    ContinuousOn ((partialV D)^[k] (Ode4.bn08RadiusSource Λ Ω2 r)) D := by
  obtain ⟨C,hC,hrows⟩ := p51e3_rows_of_inputs n k κ C_B K₉ K₁₁ K₁₃ K₄ hC_B
  let w := Elem.b0c n^2+1
  let U_E := min U (min (1/2) ((4*C_B)^(-(1/w))))
  let V_E := min Vstar (Real.log 2/(2*C_H*C_P))
  have hB : 0 < C_B := by linarith
  have hw : 0 < w := by dsimp [w]; positivity
  have hUE : 0 < U_E := by dsimp [U_E]; positivity
  have hVE : 0 < V_E := by
    apply lt_min hVstar
    exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  refine ⟨U_E,V_E,C,hUE,hVE,hC,rfl,rfl,?_⟩
  intro uIn V₀ huIn hu hV₀ hV Ω2 r φ
  dsimp only
  intro hs hBase h4 h9 h11 h13
  have hr : ∀ p ∈ exterior uIn V₀, 0 < r p := by
    intro p hp
    have hpu : p.1 < 0 := hp.1.2
    have hle : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hpu,abs_of_neg hu]
      linarith [hp.1.1]
    have hcut : |p.1| ≤ (4*C_B)^(-(1/w)) :=
      hle.trans (huIn.trans ((min_le_right U _).trans (min_le_right _ _)))
    have hsmall := p51e3Rpos_cutoff hB hw (abs_nonneg _) hcut
    obtain ⟨_h1,_h2,_h3,h5,h6,_⟩ := hBase p hp
    have hlo := (p51e3Rpos_pointwise hpu h5 h6 hsmall).1
    exact (div_pos (abs_pos.mpr hpu.ne) (by norm_num)).trans_le hlo
  have hIn : (Ico uIn 0).Nontrivial := by
    refine ⟨uIn,⟨le_rfl,hu⟩,uIn/2,⟨by linarith,by linarith⟩,?_⟩
    linarith
  have hJn : (Icc (0:ℝ) V₀).Nontrivial :=
    ⟨0,⟨le_rfl,hV₀.le⟩,V₀,⟨hV₀.le,le_rfl⟩,hV₀.ne⟩
  have hm := p51e3Mix ordConnected_Ico ordConnected_Icc hIn hJn hs hr
  have hk : 1 ≤ k := by have := hs.1; omega
  refine ⟨hrows uIn V₀ Ω2 r φ hBase h4 h9 h11 h13,?_,
    (hm.2.2.1 k hk le_rfl).1,(hm.2.2.1 k hk le_rfl).2,?_⟩
  · intro p hp
    exact ⟨(hm.1 k hk le_rfl p hp).1,(hm.1 k hk le_rfl p hp).2,
      by simpa only [Nat.add_sub_cancel,exterior] using hm.2.1 (k+1) (by omega) le_rfl p hp⟩
  · simpa only [Nat.add_sub_cancel,exterior] using hm.2.2.2 (k+1) (by omega) le_rfl

end CriticalCollapse.P51x289
