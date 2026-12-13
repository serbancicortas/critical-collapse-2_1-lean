module

public import CriticalCollapse.Proofs.P66ExtB.AttainedStripLowerRadius

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 B0x287 B0ChainB DoubleNull Elem Geom NCData P51x289 P66ExtA Rrx294

/-- Graph node P66-B (P66-BOOTSTRAP L452–472). The absolute B1 and B3
asymptotics and comparisons follow from the attained matching trace,
strip width, pointwise rows, and the radius transport equation. -/
theorem p66B_on_source_background_from_matched_trace
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H)
    (η : ℝ) (hη : 0 < η) (hηn : η ≤ 1/(2*(n : ℝ)))
    (hηα : η ≤ 2-b0alpha n) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U > 0, ∃ Vstar > 0, ∃ CD > 0, ∀ uIn V0 : ℝ,
      uIn < 0 → |uIn| ≤ U → 0 < V0 → V0 ≤ Vstar →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
          φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V0) r (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
      ∀ (B : ExteriorBackground 3 n Λ κ C_H uIn) (F₀ : ExteriorAuxiliaryFamily B V0),
        localCkLimit 3 uIn V0 F₀.lapse Ω →
        localCkLimit 4 uIn V0 F₀.radius r →
        localCkLimit 3 uIn V0 F₀.scalar φ →
      ∃ e > 0, ∀ eps ∈ Ioo (0 : ℝ) e,
        let b := uEps eps
        let q := b0c n^2
        let x := epsilonVSeam n (b0c n) Λ eps
        let γ := fun z => Ω (b,z)/derivWithin (fun t => r (b,t)) (Icc x V0) z
        let F := fun z => ∫ t in (0 : ℝ)..z, (2*|b|^q/γ t)^(eps*(2-eps))
        let V := Function.invFunOn F (Icc x V0)
        let N := Icc uIn b ×ˢ Icc (F x) 0
        ∃ Ωw rw φw : ℝ × ℝ → ℝ,
        uIn < b ∧ F x < 0 ∧ 0 < F V0 ∧
        IsDoubleNullSolution 3 Λ N Ωw rw φw ∧
        (∀ z ∈ Icc (F x) 0, rw (b,z) = r (b,V z) ∧ φw (b,z) = (1-eps)*φ (b,V z) ∧
          Real.log (Ωw (b,z)) = -eps*q*(2-eps)*Real.log |b|+Real.log (Ω (b,V z))) ∧
        (∀ p ∈ N, 0 < rw p) ∧
        ∀ u ∈ Icc uIn b,
          |partialU N φw (u,0)| ≤ CD*|u|^(-1 : ℝ) ∧
          |rw (u,0)+u/2| ≤ CD*|u|^(q+2) ∧
          |partialU N rw (u,0)+1/2| ≤ CD*|u|^(q+1) ∧
          |u|/4 ≤ rw (u,0) ∧ rw (u,0) ≤ 3*|u|/4 ∧
          1/4 ≤ -partialU N rw (u,0) ∧ -partialU N rw (u,0) ≤ 3/4 := by
  intro κ
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let ηs : ℝ := 1/(4*(n : ℝ))
  have hηs : 0 < ηs := div_pos one_pos (mul_pos (by norm_num) hnPos)
  obtain ⟨US,hUS,VS,hVS,CG,hCG,A₀,hA₀,K_W,hKW,hStrip⟩ :=
    p66_attainedStrip_with_lower_radius_on_source_background n hn Λ hΛ C_H hCH ηs hηs le_rfl
  let q := b0c n^2
  let A := A₀*(4 : ℝ)^q
  let M := K_W^(2*(n : ℝ))
  let R := A+CG*(1+M)
  let CD := max CG (max R (A+(|Λ|/2)*CG*(R+1)))
  have hCD : 0 < CD := (zero_lt_one.trans_le hCG).trans_le (le_max_left _ _)
  let U := min US (min 1 (1/(4*CD)))
  refine ⟨U,lt_min hUS (lt_min one_pos (div_pos one_pos (mul_pos (by norm_num) hCD))),
    VS,hVS,CD,hCD,?_⟩
  intro a V₀ ha haU hV₀ hV₀E Ω r φ hSol B F₀ hΩ hr hφ
  obtain ⟨e,he,hSource⟩ := hStrip a V₀ ha (haU.trans (min_le_left _ _))
    hV₀ hV₀E Ω r φ hSol B F₀ hΩ hr hφ
  obtain ⟨δ,hδ,hCut⟩ := cutoff_uniform_threshold (abs_pos.mpr ha.ne) (lt_min he one_pos)
  refine ⟨δ,hδ.1,?_⟩
  intro eps heps b q' x γ F V N
  obtain ⟨hε,_,hAbs⟩ := hCut eps heps
  have hNeg : b < 0 := uEps_neg heps.1
  have hab : a < b := by
    rw [abs_of_neg hNeg,abs_of_neg ha] at hAbs
    exact neg_lt_neg_iff.mp hAbs
  have hE : eps ∈ Ioo 0 e := ⟨heps.1,hε.2.trans_le (min_le_left _ _)⟩
  have hE1 : eps ∈ Ioc 0 (1 : ℝ) := ⟨heps.1,hε.2.le.trans (min_le_right _ _)⟩
  have ha1 := haU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall : CD*|a| ≤ 1/4 := by
    have h := haU.trans ((min_le_right _ _).trans (min_le_right _ _))
    have ht := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hCD)).mp h
    linarith only [ht]
  obtain ⟨Ωw,rw,φw,rBelow,hlo,hW,hs,_,_,_,hOut,hrows,hWidth1,hWidth,hLower⟩ := hSource eps hE hab
  have hq : b0c n^2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, (b0Par_c_sq_mem n hn).1.2.le⟩
  have hR := incomingRadius_asymptotics_from_matched_trace hn hE1 hab ha1 hlo hWidth1 hq
    hA₀.le (zero_le_one.trans hCG) (zero_le_one.trans hKW) hWidth (rBelow := rBelow) hs
    (fun p hp => by
      obtain ⟨hv,hv',_,_,_,hΩ',_,_,_,_,_,_,_,hφ'⟩ := hrows p hp
      exact ⟨(by positivity : 0 ≤ CG⁻¹*(|p.1|^(q+2)+|p.2|^(2*(n : ℝ)-1))).trans hv,
        hv',hΩ',hφ'⟩)
    (fun u hu => (hLower u hu).1)
    (fun u hu => (hLower u hu).2) hSmall
  exact ⟨Ωw,rw,φw,hab,hlo,hW,hs,hOut,hR⟩

end CriticalCollapse.P66ExtB
