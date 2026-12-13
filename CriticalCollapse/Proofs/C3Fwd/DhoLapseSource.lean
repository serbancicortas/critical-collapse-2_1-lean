module

public import CriticalCollapse.Proofs.C3Fwd.DhoIntegrand
public import CriticalCollapse.Proofs.C3Fwd.LapseEvolution
public import CriticalCollapse.Proofs.Cm232.Commutation

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DHO, source top-lapse transport (P52-GAPS L229–237):
all original equations, the physical source rates and the V-free outgoing
edge give the actual top lapse-difference estimate and the full integrand
clause. The top tangential derivative, commutation and integrand estimate
are internal consequences, not hypotheses. -/
theorem p53gDho_lapse_from_source_rates
    {n : ℕ} {Λ a ε T u V χ w η₁ η₂ η₄ B : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hε0 : 0 < ε) (hεa : ε < -a) (ha1 : |a| ≤ 1)
    (hT : 0 < T) (hT1 : T ≤ 1) (hu : u ∈ Icc a (-ε)) (hV : V ∈ Icc 0 T)
    (hB : 0 ≤ B) (hw : 1 ≤ w) (hχ : 0 ≤ χ) (hχw : χ ≤ w)
    (hη₁ : 0 ≤ η₁) (hη₁₂ : η₁ ≤ η₂) (hη₁₄ : η₁ ≤ η₄)
    (hδ : IsDoubleNullSolution (n+1) Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hε : IsDoubleNullSolution (n+1) Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rε p)
    (hud : ∀ s ∈ Icc a (-ε), ∀ j ≤ n,
      |partialU (Icc a (-ε) ×ˢ Icc 0 T) ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] φδ) (s,V)| ≤ B*|s|^((j:ℝ)*w-1))
    (hue : ∀ s ∈ Icc a (-ε), ∀ j ≤ n,
      |partialU (Icc a (-ε) ×ˢ Icc 0 T) ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] φε) (s,V)| ≤ B*|s|^((j:ℝ)*w-1))
    (hvd : ∀ s ∈ Icc a (-ε), ∀ j ≤ n,
      |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j+1] φδ) (s,V)| ≤ B*|s|^(((j:ℝ)+1)*w))
    (hve : ∀ s ∈ Icc a (-ε), ∀ j ≤ n,
      |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j+1] φε) (s,V)| ≤ B*|s|^(((j:ℝ)+1)*w))
    (hdu : ∀ s ∈ Icc a (-ε), ∀ j ≤ n,
      |partialU (Icc a (-ε) ×ˢ Icc 0 T) ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] φδ) (s,V)-
        partialU (Icc a (-ε) ×ˢ Icc 0 T) ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] φε) (s,V)| ≤
          B*ε^χ*V^(3/2:ℝ)*|s|^((j:ℝ)*w+η₄-1))
    (hdv : ∀ s ∈ Icc a (-ε), ∀ j : ℕ, j ≤ n → j+1 < n+1 →
      |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j+1] φδ) (s,V)-
        ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j+1] φε) (s,V)| ≤
          B*ε^χ*V^(3/2:ℝ)*|s|^(((j:ℝ)+1)*w+η₄))
    (htop : ∀ s ∈ Icc a (-ε), |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n+1] φδ) (s,V)-
      ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n+1] φε) (s,V)| ≤
        B*ε^χ*V*|s|^(((n:ℝ)+1)*w+η₁))
    (hΩ : ∀ s ∈ Icc a (-ε), |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n] Ωδ) (s,V)-
      ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n] Ωε) (s,V)| ≤
        B*ε^χ*V*|s|^((n:ℝ)*w+(w-1)+η₂))
    (hedge : |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n+1]
      (fun p => Real.log (Ωδ p)-Real.log (Ωε p))) (-ε,V)| ≤ B*ε^(((n:ℝ)+1)*w)) :
    |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n+1]
      (fun p => Real.log (Ωδ p)-Real.log (Ωε p))) (u,V)| ≤
      (((2:ℝ)^(n+1)*B^2+|Λ| *B/2)+B)*ε^χ*|u|^(((n:ℝ)+1)*w-χ) ∧
    |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n]
      (Ode4.bn08LogSource Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωδ φδ)) (u,V)-
      ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n]
      (Ode4.bn08LogSource Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωε φε)) (u,V)| ≤
      ((2:ℝ)^(n+1)*B^2+|Λ| *B/2)*ε^χ*V*|u|^(((n:ℝ)+1)*w+η₁-1) := by
  have hab : a < -ε := by linarith
  have hcl : Icc a (-ε) ×ˢ Icc 0 T ⊆ closure (interior (Icc a (-ε) ×ˢ Icc 0 T)) :=
    Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,left_mem_Icc.mpr hab.le,-ε,right_mem_Icc.mpr hab.le,hab.ne⟩
      ⟨0,left_mem_Icc.mpr hT.le,T,right_mem_Icc.mpr hT.le,hT.ne⟩
  have hx (s : ℝ) (hs : s ∈ Icc a (-ε)) : 0 < |s| ∧ |s| ≤ 1 := by
    have hs0 : s < 0 := by linarith [hs.2]
    refine ⟨abs_pos.mpr hs0.ne,?_⟩
    have ha0 : a < 0 := by linarith
    rw [abs_of_neg ha0] at ha1
    rw [abs_of_neg hs0]
    linarith [hs.1]
  have hsource (s : ℝ) (hs : s ∈ Icc a (-ε)) :=
    p53gDho_integrand_from_source_rates ordConnected_Icc
      ⟨0,left_mem_Icc.mpr hT.le,T,right_mem_Icc.mpr hT.le,hT.ne⟩ hδ hε hcl ⟨hs,hV⟩ hB
      (hx s hs).1 (hx s hs).2 hV.1 (hV.2.trans hT1) hε0 hη₁₄ hη₁₂
      (hud s hs) (hue s hs) (hvd s hs) (hve s hs) (hdu s hs) (hdv s hs) (htop s hs) (hΩ s hs)
  constructor
  · apply p53gDho_lapse_from_equations hε0 hεa hT hT1 hu (hx u hu).2 hV
      (by positivity) hB
      (by nlinarith [show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n])
      (by nlinarith [show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n])
      (by linarith) hδ hε hrδ hrε
      (fun s hs => hsource s ⟨hu.1.trans hs.1,hs.2⟩) hedge
  · exact hsource u hu

end CriticalCollapse.C3Fwd
