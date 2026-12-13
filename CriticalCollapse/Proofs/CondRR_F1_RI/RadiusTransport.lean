module

public import CriticalCollapse.Proofs.RiEps.RadiusMixedFourth
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusMajorants
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory DoubleNull RrChainA RiEps

set_option autoImplicit false

/-- An incoming segment carries any differentiable quantity with its
pointwise incoming derivative bound. -/
theorem rrF1RI_horizontalChange {G : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u b v M : ℝ} (hf : DifferentiableOn ℝ f G) (hub : u ≤ b)
    (hseg : ∀ s ∈ Icc u b, (s,v) ∈ G)
    (hM : ∀ s ∈ Ioo u b, |partialU G f (s,v)| ≤ M) :
    |f (u,v)-f (b,v)| ≤ (b-u)*M := by
  have hDeriv (s : ℝ) (hs : s ∈ Ioo u b) :
      HasDerivAt (fun t => f (t,v)) (partialU G f (s,v)) s := by
    have hPath : HasDerivWithinAt (fun t : ℝ => (t,v)) ((1:ℝ),0) (Icc u b) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
    exact ((hf _ (hseg s ⟨hs.1.le,hs.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt s hPath hseg).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hh := norm_sub_le_integral_of_norm_deriv_le_of_le hub
    (hf.continuousOn.comp (by fun_prop) hseg)
    (fun s hs => (hDeriv s hs).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun s hs => by
      change ‖deriv (fun t => f (t,v)) s‖ ≤ M
      rw [(hDeriv s hs).deriv,Real.norm_eq_abs]
      exact hM s hs))
    (intervalIntegrable_const (c := M))
  simpa only [Function.comp_apply,Real.norm_eq_abs,abs_sub_comm,intervalIntegral.integral_const,smul_eq_mul] using hh

/-- The third outgoing radius jet at the centre is fixed by the radius
equation and the vanishing second jet along the diagonal. -/
theorem rrF1RI_centreThirdRadius {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ t : ℝ} (hs : IsDoubleNullSolution 3 Λ G Ω r φ)
    (hcl : G ⊆ closure (interior G)) {c : ℝ} (hd : HasCenterData G (phiCenterLog c) Ω r φ)
    (ht : (t,t) ∈ G) (hDiag : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ G} t) :
    partialV G (partialV G (partialV G r)) (t,t) = -Λ/4 := by
  have hs₂ := LocRi191.gtContU_solution_two hs
  have hZero (s : ℝ) (hs' : (s,s) ∈ G) : partialV G (partialV G r) (s,s) = 0 :=
    (r63b4_radiusSecondCentre hs₂ hd hs').2
  have hr₂ : ContDiffOn ℝ 2 (partialV G r) G :=
    contDiffOn_partialV (hs.2.2.2.1.of_le (by norm_num)) hs.2.1
  have hTan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0)
    (differentiableWithinAt_partialV hr₂ hs.2.1 ht) hZero hDiag (hs.2.1 _ ht) ht
  have hWave := (Rij276.radiusWave_derivatives hs₂ hcl _ ht).1
  have hData := hd.2 (t,t) ht rfl
  rw [(hd.1 _ ht).2.mpr rfl,hData.2.2.2.2.1,hData.1] at hWave
  linarith only [hWave,hTan]

/-- Two outgoing differentiations of the radius wave equation give the
incoming derivative needed to transport the third outgoing radius jet. -/
theorem rrF1RI_mixedFourthRadius {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ d A B C R : ℝ} (hs : IsDoubleNullSolution 3 Λ G Ω r φ)
    (hcl : G ⊆ closure (interior G)) (hd : d ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R)
    {p : ℝ × ℝ} (hp : p ∈ G) (huv : p.1 ≤ p.2) (hv : p.2 < 0)
    (hu : |p.1| ≤ 1) :
    let X := |p.1|/|p.2|
    0 ≤ r p → r p ≤ R*|p.1| →
    |partialV G r p| ≤ (A/2)*X^d →
    |partialV G (partialV G r) p| ≤ C*r p*X^(d+1) →
    Ω p ≤ A*X^d → |partialV G Ω p| ≤ B*X^d/|p.2| →
    |partialV G (partialV G Ω) p| ≤ R*X^d/|p.2|^2 →
    |partialU G (partialV G (partialV G (partialV G r))) p| ≤
      |Λ/2| *(R^2+A*B+A*C*R)*X^(d+1)/|p.2| := by
  intro X hr hrU hrv hrvv hΩ hΩv hΩvv
  have hV := abs_pos.mpr hv.ne
  have hU := abs_pos.mpr (huv.trans_lt hv).ne
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hv,abs_of_neg (huv.trans_lt hv)]
    exact neg_le_neg huv
  have hX : 0 < X := div_pos hU hV
  have hX₁ : 1 ≤ X := (one_le_div hV).2 hVU
  have hXd : X^d ≤ X := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX₁ hd
  have hShift : X^(d+1) = X^d*X := Real.rpow_add_one hX.ne' _
  have hSize : |p.1| *X^d ≤ |p.2|⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hXd hU.le).trans ?_
    dsimp only [X]
    rw [← mul_div_assoc, ← one_div]
    apply div_le_div_of_nonneg_right _ hV.le
    nlinarith only [mul_nonneg hU.le (sub_nonneg.mpr hu), hu]
  have hO : |Ω p| ≤ A*X^d := by rw [abs_of_pos (hs.2.2.2.2.2.1 p hp)]; exact hΩ
  have hR₁ : r p*|partialV G (partialV G Ω) p| ≤ R^2*X^(d+1)/|p.2| := by
    calc
      _ ≤ (R*|p.1|)*(R*X^d/|p.2|^2) := by gcongr
      _ = _ := by rw [hShift]; dsimp only [X]; ring
  have hR₂ : 2*|partialV G r p| *|partialV G Ω p| ≤ A*B*X^(d+1)/|p.2| := by
    calc
      _ ≤ 2*((A/2)*X^d)*(B*X^d/|p.2|) := by gcongr
      _ = A*B*X^d*X^d/|p.2| := by ring
      _ ≤ _ := by
        rw [hShift]
        refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hXd
          (show 0 ≤ A*B*X^d by positivity)).trans_eq (by ring)) hV.le
  have hR₃ : |Ω p| *|partialV G (partialV G r) p| ≤ A*C*R*X^(d+1)/|p.2| := by
    calc
      _ ≤ (A*X^d)*(C*r p*X^(d+1)) := by gcongr
      _ ≤ (A*X^d)*(C*(R*|p.1|)*X^(d+1)) := by gcongr
      _ = (A*C*R*X^(d+1))*(|p.1| *X^d) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hSize (by positivity)).trans_eq (by ring)
  rw [(radius_mixedFourth_equations hs hcl hp).2.2.2,abs_mul]
  have htri₁ := abs_add_le (r p*partialV G (partialV G Ω) p)
    (2*partialV G r p*partialV G Ω p)
  have htri₂ := abs_add_le (r p*partialV G (partialV G Ω) p+2*partialV G r p*partialV G Ω p)
    (Ω p*partialV G (partialV G r) p)
  simp only [abs_mul,abs_of_nonneg hr,show |(2:ℝ)| = 2 by norm_num] at htri₁ htri₂
  refine (mul_le_mul_of_nonneg_left (show _ ≤
    R^2*X^(d+1)/|p.2| + A*B*X^(d+1)/|p.2| + A*C*R*X^(d+1)/|p.2| by
      linarith only [htri₁,htri₂,hR₁,hR₂,hR₃]) (abs_nonneg (Λ/2))).trans_eq (by ring)

end CriticalCollapse.Cond
