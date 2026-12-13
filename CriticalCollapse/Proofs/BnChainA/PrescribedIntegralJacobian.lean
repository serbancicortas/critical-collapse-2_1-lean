module

public import CriticalCollapse.Proofs.BnChainA.ExteriorSizeFromStrip

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 B0x287 DoubleNull Elem LocRi191 NCData P51x289 P66ExtB

/-- On the actual B0 exterior limit, the positive first Jacobian bound
is uniform before the choice of the fixed cone and epsilon. The P66
inverse estimate is translated to the actual whole-cone integral,
with the two exterior endpoints included (BNASM-CLOSE §3). -/
theorem bnasmC0_background_integral_lower (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    let κ := kappaLN n (b0c n) Λ
    let q := b0c n^2
    ∃ U_E V_E κ₁ : ℝ, 0 < U_E ∧ 0 < V_E ∧ 0 < κ₁ ∧
    ∀ (a V₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
       (∀ k : ℕ,
         ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
         ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
         ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
       ∀ u ∈ Ico a 0,
         r (u,b0VGamma n u) = 0 ∧
         hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
         φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
         partialV (b0P n a V₀) r (u,b0VGamma n u) /
           (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
    ∀ (B : ExteriorBackground 3 n Λ κ C_H a) (F₀ : ExteriorAuxiliaryFamily B V₀),
      localCkLimit 3 a V₀ F₀.lapse Ω →
      localCkLimit 4 a V₀ F₀.radius r →
      localCkLimit 3 a V₀ F₀.scalar φ →
    ∃ δ > 0,
    ∀ eps ∈ Ioo 0 δ,
      let vneg := b0Vchart n (vCurveEps (b0c n) Λ eps (uEps eps))
      let I := Icc vneg V₀
      let γ := fun x => Ω (uEps eps,x)/derivWithin (fun y => r (uEps eps,y)) I x
      let F := fun x => ∫ z in (0 : ℝ)..x, (2*|uEps eps|^q/γ z)^(eps*(2-eps))
      IsIncrDiffeoOn 4 F (Function.invFunOn F I) I (Icc (F vneg) (F V₀)) →
      ∀ x ∈ Icc 0 V₀, κ₁ ≤ derivWithin F (Icc 0 V₀) x := by
  intro κ q
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    rw [b0c_sq_eq n hn]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ (by positivity)).2
    linarith
  obtain ⟨U,Vstar,CE,hU,hVstar,hCE,hBackground⟩ :=
    p66_source_background_restrictions n hn Λ hΛ C_H hCH
  let A := max (max CE (4/κ)) 1
  let κJ := 128*A^2
  have hκJ : 0 < κJ := mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _)
  refine ⟨U,Vstar,κJ⁻¹,hU,hVstar,inv_pos.mpr hκJ,?_⟩
  intro a V₀ ha haU hV₀ hVV Ω r φ hBG B F₀ hΩlim hRlim hφlim
  obtain ⟨ε₁,hε₁,_,hExt,hNeg,hDomain,hSlope,hRows,hMatch⟩ :=
    hBackground a V₀ 1 ha haU hV₀ hVV one_pos Ω r φ hBG B F₀ hΩlim hRlim hφlim
  let vneg := fun eps => b0Vchart n (vCurveEps (b0c n) Λ eps (uEps eps))
  let Sminus := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  obtain ⟨dJ,hdJ,hJac⟩ := p66Jac_from_background_rows hCE hκ hq0 hq1
    (b0Par_two_sub_alpha n hn).2.1 a V₀ ε₁ Λ ha hV₀ hε₁ Ω r φ vneg Sminus
      hExt hNeg hDomain hSlope hRows hMatch
  refine ⟨dJ,hdJ,?_⟩
  intro eps he vn I γ F hChart x hx
  obtain ⟨_,hEps,hZero,_,_,_,_,_,_,_,_,_,_,_,hInv⟩ := hJac eps he
  have hvn : vn < 0 := (hDomain eps ⟨he.1,hEps⟩).1
  have hF0 : F 0 = 0 := hZero
  have hxI : x ∈ I := ⟨hvn.le.trans hx.1,hx.2⟩
  have h0I : (0 : ℝ) ∈ I := ⟨hvn.le,hV₀.le⟩
  have hFx := hChart.mapsTo hxI
  have hFx0 : 0 ≤ F x := by
    have hmono := hChart.strictMonoOn.monotoneOn h0I hxI hx.1
    rwa [hF0] at hmono
  have hPoint := hInv (F x) ⟨hFx0,hFx.2⟩
  have hUpper : derivWithin (Function.invFunOn F I) (Icc (F vn) (F V₀)) (F x) ≤ κJ :=
    hPoint.2.2.1
  rw [hChart.derivWithin_inv_eq (by norm_num) hFx,hChart.leftInvOn hxI] at hUpper
  have hSub : Icc (0 : ℝ) V₀ ⊆ I := Icc_subset_Icc hvn.le le_rfl
  rw [derivWithin_subset hSub (uniqueDiffOn_Icc hV₀ x hx)
    (hChart.contDiffOn.differentiableOn (by norm_num) _ hxI)]
  exact (inv_le_comm₀ hκJ (hChart.derivWithin_pos (by norm_num) hxI)).2 hUpper

end CriticalCollapse.BnChainA
