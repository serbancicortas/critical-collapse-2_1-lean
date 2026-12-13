module

public import CriticalCollapse.Proofs.P66ExtA.BondiSlice
public import CriticalCollapse.Proofs.P66ExtA.BondiEquations
public import CriticalCollapse.Proofs.P66ExtA.RadialChart
public import CriticalCollapse.Proofs.P66ExtA.Size
public import CriticalCollapse.Proofs.GGGou2.Identities

@[expose] public section
namespace CriticalCollapse.Remainder
open Set P66ExtA

/-- Graph node EXT-B3 (EXTE-CLOSE §4): the first radial derivative of
an actual chart pullback, on the closed source and image intervals. -/
theorem remainder_radialPullback_first {I J : Set ℝ} {r f F : ℝ → ℝ} {v : ℝ}
    (_hI : UniqueDiffOn ℝ I) (hv : v ∈ I) (hmap : MapsTo r I J)
    (hF : DifferentiableWithinAt ℝ F J (r v))
    (hr : DifferentiableWithinAt ℝ r I v) (hrv : derivWithin r I v ≠ 0)
    (heq : EqOn (F ∘ r) f I) :
    derivWithin F J (r v) = derivWithin f I v / derivWithin r I v := by
  rw [BondiConv2.radialFirst hF hr hmap hrv,
    derivWithin_congr heq (heq hv)]

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c3-exterior
(TeX L.2809–2814; EXT-B3, EXTE-CLOSE §4): every Bondi C3 row for an
actual double-null solution from the P66-APP size estimates. The actual
radial inverse and the three Bondi transport equations are constructed
and proved here. The constant precedes all domain endpoints, fields and
slice choices, preserving epsilon uniformity. The unproved predecessor
is the actual P66-APP solution/size supply, stated explicitly below. -/
theorem bondiC3_from_size
    {C Λ : ℝ} (hC : 1 ≤ C) (hΛ : Λ ≤ 0) :
    ∃ K > 0, ∀ (a b W q : ℝ), a < b → b < 0 → 0 < W →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
    (IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) Ω r φ ∧
      ∀ p ∈ exteriorRectangle a b W,
        |p.1|/C ≤ r p ∧ |r p| ≤ C*|p.1| ∧
        |p.1|^(q+2)/C ≤ partialV (exteriorRectangle a b W) r p ∧
        partialV (exteriorRectangle a b W) r p ≤ C*|p.1|^(q+2) ∧
        |p.1|^q/C ≤ Ω p ∧ Ω p ≤ C*|p.1|^q ∧
        |partialU (exteriorRectangle a b W) r p| ≤ C ∧
        |partialU (exteriorRectangle a b W) φ p| ≤ C/|p.1| ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV (exteriorRectangle a b W))^[j] φ) p| ≤
            C*|p.1|^((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (2 : ℕ) 3,
          |((partialV (exteriorRectangle a b W))^[j] r) p| ≤
            C*|p.1|^((j : ℝ)*(q+1)+1))) →
    let Q := exteriorRectangle a b W
    let I := Icc (0 : ℝ) W
    ∀ u ∈ Icc a b,
      let R := fun v => r (u,v)
      let J := Icc (R 0) (R W)
      let V := Function.invFunOn R I
      let γ := fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ)
      let g := fun ρ => Gt36.bondiGammabar Q r (u,V ρ)
      let Φ := fun ρ => φ (u,V ρ)
      let N := fun ρ => partialU Q φ (u,V ρ)
      ContDiffOn ℝ 3 γ J ∧ ContDiffOn ℝ 3 g J ∧
      ContDiffOn ℝ 3 Φ J ∧ ContDiffOn ℝ 3 N J ∧
      ∀ v ∈ I,
        K⁻¹/|u|^2 ≤ γ (R v) ∧ γ (R v) ≤ K/|u|^2 ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j γ J (R v)| ≤ K/|u|^(j+2)) ∧
        |g (R v)| ≤ K ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j g J (R v)| ≤ K/|u|^j) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j Φ J (R v)| ≤ K/|u|^j) ∧
        |N (R v)| ≤ K/|u| ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j N J (R v)| ≤ K/|u|^(j+1)) ∧
        derivWithin N J (R v) =
          (g (R v)*derivWithin Φ J (R v)/2-N (R v))/(2*R v) := by
  let D := 1+2*C+2*C^2+8*C^8
  have hC0 : 0 < C := by linarith
  have hC58 : C^5 ≤ C^8 := pow_le_pow_right₀ hC (by omega)
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [pow_nonneg hC0.le 8, sq_nonneg C]
  have hCD : C ≤ D := by dsimp [D]; nlinarith [pow_nonneg hC0.le 8, sq_nonneg C]
  have hC2D : C^2 ≤ D := by dsimp [D]; nlinarith [pow_nonneg hC0.le 8, sq_nonneg C]
  have h2CD : 2*C ≤ D := by dsimp [D]; nlinarith [pow_nonneg hC0.le 8, sq_nonneg C]
  have h8D : 8*C^8 ≤ D := by dsimp [D]; nlinarith [pow_nonneg hC0.le 8, sq_nonneg C]
  obtain ⟨K,hK,hBounds⟩ := bondiSlice_three_bounds hD (abs_nonneg Λ)
  refine ⟨K,hK,?_⟩
  intro a b W q hab hb hW Ω r φ hP66App
  obtain ⟨hsol,hSize⟩ := hP66App
  let Q := exteriorRectangle a b W
  let I := Icc (0 : ℝ) W
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hW
  have hQ : UniqueDiffOn ℝ Q := hsol.2.1
  have hQClosure : Q ⊆ closure (interior Q) := by
    change Icc a b ×ˢ Icc 0 W ⊆ _
    rw [show interior Q = Ioo a b ×ˢ Ioo 0 W by
      simp only [Q, exteriorRectangle, interior_prod_eq, interior_Icc],
      closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hW.ne]
  have hvPos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < partialV Q r p := by
    have hp0 : p.1 < 0 := hp.1.2.trans_lt hb
    exact (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hp0.ne) _) hC0).trans_le
      (hSize p hp).2.2.1
  obtain ⟨_,hΓ,hG,_⟩ := Gt36.gt36_forward_regularity hsol hvPos
  have hNQ : ContDiffOn ℝ 2 (partialU Q φ) Q :=
    Calc.contDiffOn_partialU hQ hsol.2.2.2.2.1
  dsimp only
  intro u hu
  let R : ℝ → ℝ := fun v => r (u,v)
  have hu0 : u < 0 := hu.2.trans_lt hb
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  let t := |u|^(q+1)
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  have slice {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f Q) :
      ContDiffOn ℝ k (fun v => f (u,v)) I :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hv => ⟨hu,hv⟩)
  have jet {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f Q)
      (v : ℝ) (hv : v ∈ I) :
      ((partialV Q)^[k] f) (u,v) = iteratedDerivWithin k (fun v => f (u,v)) I v :=
    GGGou2.iterate_partialV_edge hI hQ hu k hf v hv
  have hR := slice hsol.2.2.2.1
  have dR (v : ℝ) (hv : v ∈ I) : derivWithin R I v = partialV Q r (u,v) := by
    simpa only [Function.iterate_one, iteratedDerivWithin_one] using
      (jet (hsol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 r Q) v hv).symm
  have hRPos (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
    rw [dR v hv]
    exact hvPos (u,v) ⟨hu,hv⟩
  obtain ⟨hRW,hImage,hmapV,hleft,hright,hV⟩ := radialChart_interval hW hR hRPos
  let J := Icc (R 0) (R W)
  let V := Function.invFunOn R I
  let γ : ℝ → ℝ := fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ)
  let g : ℝ → ℝ := fun ρ => Gt36.bondiGammabar Q r (u,V ρ)
  let Φ : ℝ → ℝ := fun ρ => φ (u,V ρ)
  let N : ℝ → ℝ := fun ρ => partialU Q φ (u,V ρ)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hRW
  have hmapR : MapsTo R I J := by
    intro v hv
    change R v ∈ Icc (R 0) (R W)
    rw [← hImage]
    exact mem_image_of_mem R hv
  have hγ : ContDiffOn ℝ 3 γ J := (slice hΓ).comp (hV.of_le (by norm_num)) hmapV
  have hg : ContDiffOn ℝ 3 g J := (slice hG).comp (hV.of_le (by norm_num)) hmapV
  have hΦ : ContDiffOn ℝ 3 Φ J := (slice hsol.2.2.2.2.1).comp (hV.of_le (by norm_num)) hmapV
  have hN : ContDiffOn ℝ 2 N J := (slice hNQ).comp (hV.of_le (by norm_num)) hmapV
  have pull {f : ℝ × ℝ → ℝ} : EqOn ((fun ρ => f (u,V ρ)) ∘ R) (fun v => f (u,v)) I := by
    intro v hv
    simp only [Function.comp_apply, show V (R v) = v from hleft hv]
  have scalarRows (v : ℝ) (hv : v ∈ I) :
      ∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j Φ J (R v)| ≤ D/|u|^j := by
    obtain ⟨hrL,hrU,hvL,hvU,hΩL,hΩU,hru,hfu,hφRows,hrRows⟩ := hSize (u,v) ⟨hu,hv⟩
    have hWeight (j : ℕ) : |u|^((j : ℝ)*(q+1)+1) = |u| *t^j := by
      dsimp only [t]
      rw [show (j : ℝ)*(q+1)+1 = (q+1)*(j : ℝ)+1 by ring,
        Real.rpow_add hx, Real.rpow_mul_natCast hx.le, Real.rpow_one, mul_comm]
    have hWeightφ (j : ℕ) : |u|^((j : ℝ)*(q+1)) = t^j := by
      rw [mul_comm, Real.rpow_mul hx.le, Real.rpow_natCast]
    have hBase : |u|^(q+2) = |u| *t := by
      rw [show q+2 = 1+(q+1) by ring, Real.rpow_add hx, Real.rpow_one]
    have hr₁ : |u| *t/C ≤ derivWithin R I v := by rw [dR v hv]; simpa only [hBase] using hvL
    have hr₂ : |iteratedDerivWithin 2 R I v| ≤ C*|u| *t^2 := by
      rw [← jet (hsol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 r Q) v hv]
      simpa only [hWeight, mul_assoc] using hrRows 2 (by constructor <;> omega)
    have hr₃ : |iteratedDerivWithin 3 R I v| ≤ C*|u| *t^3 := by
      rw [← jet (hsol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 3 r Q) v hv]
      simpa only [hWeight, mul_assoc] using hrRows 3 (by constructor <;> omega)
    have hfRows (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 3) :
        |iteratedDerivWithin j (Φ ∘ R) I v| ≤ C*t^j := by
      rw [iteratedDerivWithin_congr pull hv,
        ← jet (hsol.2.2.2.2.1.of_le (by exact_mod_cast hj.2) : ContDiffOn ℝ j φ Q) v hv]
      simpa only [hWeightφ] using hφRows j hj
    obtain ⟨b₁,b₂,b₃⟩ := scalarRadial_three_bounds hI hJ hv hmapR (hΦ _ (hmapR hv))
      ((hR v hv).of_le (by norm_num)) hx ht hC hr₁ hr₂ hr₃
      (by simpa only [iteratedDerivWithin_one, pow_one] using hfRows 1 (by constructor <;> omega))
      (hfRows 2 (by constructor <;> omega)) (hfRows 3 (by constructor <;> omega))
    intro j hj
    have h12 : C^2 ≤ D := hC2D
    have h25 : 2*C^5 ≤ D := by nlinarith [hC58, h8D, pow_nonneg hC0.le 8]
    have hCases : j=1 ∨ j=2 ∨ j=3 := by obtain ⟨h1,h3⟩ := hj; omega
    rcases hCases with rfl | rfl | rfl
    · simpa only [iteratedDerivWithin_one, pow_one] using
        b₁.trans (div_le_div_of_nonneg_right h12 hx.le)
    · exact b₂.trans (div_le_div_of_nonneg_right h25 (by positivity))
    · exact b₃.trans (div_le_div_of_nonneg_right h8D (by positivity))
  have first {f : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
      (hf : ContDiffOn ℝ 1 f Q) (hF : ContDiffOn ℝ 1 F J)
      (hpull : EqOn (F ∘ R) (fun v => f (u,v)) I)
      (v : ℝ) (hv : v ∈ I) :
      derivWithin F J (R v) = partialV Q f (u,v) / partialV Q r (u,v) := by
    have hd := remainder_radialPullback_first hI hv hmapR (hF.differentiableOn (by norm_num) _ (hmapR hv))
      (hR.differentiableOn (by norm_num) v hv) (hRPos v hv).ne' hpull
    rw [dR v hv] at hd
    have hj := jet hf v hv
    simp only [Function.iterate_one, iteratedDerivWithin_one] at hj
    rw [← hj] at hd
    exact hd
  have hEquations (ρ : ℝ) (hρ : ρ ∈ J) :
      derivWithin γ J ρ = γ ρ*ρ*(derivWithin Φ J ρ)^2 ∧
      derivWithin g J ρ = |Λ| *ρ*γ ρ ∧
      derivWithin N J ρ = (g ρ*derivWithin Φ J ρ/2-N ρ)/(2*ρ) := by
    let v := V ρ
    have hv : v ∈ I := hmapV hρ
    have hRv : R v = ρ := hright hρ
    have hp : (u,v) ∈ Q := ⟨hu,hv⟩
    have hrp : 0 < r (u,v) := (div_pos hx hC0).trans_le (hSize (u,v) hp).1
    obtain ⟨hγeq,hgeq,hNeq⟩ := bondiPullback_equations hsol hΛ hp (hQClosure hp) hrp (hvPos _ hp)
    have hφfirst := first (hsol.2.2.2.2.1.of_le (by norm_num)) (hΦ.of_le (by norm_num)) pull v hv
    have hγfirst := first (hΓ.of_le (by norm_num)) (hγ.of_le (by norm_num)) pull v hv
    have hgfirst := first (hG.of_le (by norm_num)) (hg.of_le (by norm_num)) pull v hv
    have hNfirst := first (hNQ.of_le (by norm_num)) (hN.of_le (by norm_num)) pull v hv
    rw [hRv] at hφfirst hγfirst hgfirst hNfirst
    have hvne := (hvPos (u,v) hp).ne'
    change r (u,v) = ρ at hRv
    refine ⟨?_,?_,?_⟩
    · rw [hγfirst,hφfirst,hγeq]
      change _ = (Gt36.bondiGamma Q Ω r (u,v))*ρ*(_/_)^2
      rw [← hRv]
      dsimp only [Q] at hvne ⊢
      field_simp [hvne]
    · rw [hgfirst,hgeq]
      change _ = |Λ| *ρ*Gt36.bondiGamma Q Ω r (u,v)
      rw [← hRv]
      dsimp only [Q] at hvne ⊢
      field_simp [hvne]
    · rw [hNfirst,hφfirst,hNeq]
      change _ = (Gt36.bondiGammabar Q r (u,v)*(_/_)/2-partialU Q φ (u,v))/(2*ρ)
      rw [← hRv]
      exact mul_div_cancel_right₀ _ hvne
  have hSliceSize (ρ : ℝ) (hρ : ρ ∈ J) :
      |u|/D ≤ ρ ∧ |ρ| ≤ D*|u| ∧
      D⁻¹/|u|^2 ≤ γ ρ ∧ |γ ρ| ≤ D/|u|^2 ∧ |g ρ| ≤ D ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j Φ J ρ| ≤ D/|u|^j) ∧
      |N ρ| ≤ D/|u| := by
    let v := V ρ
    have hv : v ∈ I := hmapV hρ
    have hp : (u,v) ∈ Q := ⟨hu,hv⟩
    have hRv : R v = ρ := hright hρ
    obtain ⟨hrL,hrU,hvL,hvU,hΩL,hΩU,hru,hfu,_,_⟩ := hSize (u,v) hp
    have hBase : |u|^(q+2) = |u| *t := by
      rw [show q+2 = 1+(q+1) by ring, Real.rpow_add hx, Real.rpow_one]
    have hOmega : |u|^q = t/|u| := by
      dsimp only [t]
      rw [Real.rpow_add hx, Real.rpow_one]
      field_simp
    have hRatio := bondiGamma_ratio_bounds hx ht hC0
      (show t/(C*|u|) ≤ Ω (u,v) by rw [hOmega] at hΩL; convert hΩL using 1; field_simp)
      (show Ω (u,v) ≤ C*t/|u| by rw [hOmega] at hΩU; simpa only [div_eq_mul_inv, mul_assoc] using hΩU)
      (show |u| *t/C ≤ partialV Q r (u,v) by simpa only [hBase] using hvL)
      (show partialV Q r (u,v) ≤ C*|u| *t by simpa only [hBase, mul_assoc] using hvU)
    have hγpos : 0 < γ ρ := by
      exact (div_pos (hsol.2.2.2.2.2.1 _ hp) (hvPos _ hp))
    have hLo : D⁻¹ ≤ (C^2)⁻¹ :=
      (inv_le_inv₀ (by linarith [hD]) (by positivity)).mpr hC2D
    refine ⟨(div_le_div_of_nonneg_left hx.le hC0 hCD).trans (by simpa only [← hRv] using hrL),
      (by simpa only [← hRv] using hrU.trans (mul_le_mul_of_nonneg_right hCD hx.le)), ?_, ?_, ?_, ?_, ?_⟩
    · apply (div_le_div_of_nonneg_right hLo (by positivity)).trans
      change (C^2)⁻¹/|u|^2 ≤ Ω (u,v)/partialV Q r (u,v)
      calc
        _ = 1/(C^2*|u|^2) := by field_simp
        _ ≤ _ := hRatio.1
    · rw [abs_of_pos hγpos]
      exact hRatio.2.trans (div_le_div_of_nonneg_right hC2D (by positivity))
    · change |-2*partialU Q r (u,v)| ≤ D
      simpa only [abs_mul, abs_neg, abs_of_pos (show (0:ℝ) < 2 by norm_num)] using
        (mul_le_mul_of_nonneg_left hru (show (0:ℝ) ≤ 2 by norm_num)).trans h2CD
    · simpa only [hRv] using scalarRows v hv
    · exact hfu.trans (div_le_div_of_nonneg_right hCD hx.le)
  obtain ⟨hN3,hAll⟩ := hBounds |u| hx J hJ γ g Φ N hγ hg hΦ hN hSliceSize
    (fun ρ hρ => (hEquations ρ hρ).1)
    (fun ρ hρ => (hEquations ρ hρ).2.1)
    (fun ρ hρ => (hEquations ρ hρ).2.2)
  refine ⟨hγ,hg,hΦ,hN3,?_⟩
  intro v hv
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hAll (R v) (hmapR hv)
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,(hEquations (R v) (hmapR hv)).2.2⟩

end CriticalCollapse.Remainder
