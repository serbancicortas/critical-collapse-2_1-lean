module

public import CriticalCollapse.Proofs.P66ExtA.PureSourceJacobian
public import CriticalCollapse.Proofs.P66ExtA.ConeContracts

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set

set_option autoImplicit false

/-- Graph node P66-JAC (P66-CLOSE §2), at one admissible cutoff.
Use the B0 exterior lower radius slope directly in the integral chart.
The Jacobian estimate applies throughout the given epsilon interval. -/
theorem p66Jac_at_prescribedCutoff
    : ∀ {CE κ q : ℝ}, 1 ≤ CE → 0 < κ → 0 ≤ q → q ≤ 1 →
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    ∀ {a V₀ ε₀ Λ : ℝ}, a < 0 → 0 < V₀ → 0 < ε₀ →
    ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {lo : ℝ → ℝ},
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, 0 < partialV D r p) →
    (∀ ε ∈ Ioo 0 ε₀, lo ε ≤ 0) →
    (∀ ε ∈ Ioo 0 ε₀, a < Elem.uEps ε →
      MapsTo (fun v => (Elem.uEps ε,v)) (Icc (lo ε) V₀) D) →
    ∀ (_hPureRows : ∀ p ∈ Ico a (0 : ℝ) ×ˢ Icc 0 V₀,
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV D)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      κ/4*|p.1|^(q+2) ≤ partialV D r p ∧
      (∀ i ≤ 4, |((partialV D)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)))),
    ∀ ε ∈ Ioo 0 ε₀, ε ≤ 1 → a < Elem.uEps ε →
      let b := Elem.uEps ε
      let U := |b|
      let S := Icc (lo ε) V₀
      let γ := fun v => Gt36.bondiGamma D Ω r (b,v)
      let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^(ε*(2-ε))
      let J := Icc (F (lo ε)) (F V₀)
      let V := Function.invFunOn F S
      let l := fun v => Real.log (γ v)
      ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V J ∧
      (κJ⁻¹*V₀ ≤ F V₀ ∧ F V₀ ≤ κJ*V₀) ∧
      MapsTo V (Icc 0 (F V₀)) (Icc 0 V₀) ∧
      ∀ w ∈ Icc 0 (F V₀),
        κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ derivWithin V J w ∧ derivWithin V J w ≤ κJ ∧
        iteratedDerivWithin 2 V J w =
          ε*(2-ε)*(derivWithin V J w)^2*derivWithin l S (V w) ∧
        |iteratedDerivWithin 2 V J w| ≤ 4*ε*κJ^2*A^2*U^(q+1) ∧
        iteratedDerivWithin 3 V J w = ε*(2-ε)*(derivWithin V J w)^3*
          (2*(ε*(2-ε))*(derivWithin l S (V w))^2+iteratedDerivWithin 2 l S (V w)) ∧
        |iteratedDerivWithin 3 V J w| ≤ 22*ε*κJ^3*A^4*U^(2*(q+1)) := by
  intro CE κ q hCE hκ hq hq1
  dsimp only
  let A := max (max CE (4/κ)) 1
  have hA : 1 ≤ A := le_max_right _ _
  have hCEA : CE ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hκA : 4/κ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA0 : 0 < A := by linarith
  have hCE0 : 0 < CE := by linarith
  have hInv : A⁻¹ ≤ CE⁻¹ := (inv_le_inv₀ hA0 hCE0).mpr hCEA
  have hInvκ : A⁻¹ ≤ κ/4 := by
    rw [inv_le_comm₀ hA0 (by positivity : 0 < κ/4)]
    simpa only [inv_div] using hκA
  intro a V₀ ε₀ Λ ha hV₀ hε₀ D Ω r φ lo hBackground hSlope hlo hMap hRows
  intro ε he he1 hab
  let b := Elem.uEps ε
  let U := |b|
  let S := Icc (lo ε) V₀
  have hb : b < 0 := Elem.uEps_neg he.1
  have hU : 0 < U := abs_pos.mpr hb.ne
  have hmap : MapsTo (fun v => (b,v)) S D := hMap ε he hab
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc ((hlo ε he).trans_lt hV₀)
  have slice {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f D) :
      ContDiffOn ℝ k (fun v => f (b,v)) S :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap
  have jet {k j : ℕ} {f : ℝ × ℝ → ℝ} (hj : j ≤ k)
      (hf : ContDiffOn ℝ k f D) (v : ℝ) (hv : v ∈ S) :
      iteratedDerivWithin j (fun v => f (b,v)) S v = ((partialV D)^[j] f) (b,v) :=
    sourceSlice_partialV_jets hBackground.2.1 hS hmap hf j hj v hv
  have hr₁ (v : ℝ) (hv : v ∈ S) :
      derivWithin (fun v => r (b,v)) S v = partialV D r (b,v) := by
    simpa only [iteratedDerivWithin_one,Function.iterate_one] using
      jet (by omega : 1 ≤ 4) hBackground.2.2.2.1 v hv
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hBackground.2.2.1.log (fun p hp => (hBackground.2.2.2.2.2.1 p hp).ne')
  have hsub : Icc (0 : ℝ) V₀ ⊆ S := Icc_subset_Icc (hlo ε he) le_rfl
  have hPositive : ∀ v ∈ S, 0 < derivWithin (fun v => r (b,v)) S v := by
    intro v hv
    rw [hr₁ v hv]
    exact hSlope (b,v) (hmap hv)
  have mono {x y : ℝ} (hh : |x| ≤ CE*y) (hy : 0 ≤ y) : |x| ≤ A*y :=
    hh.trans (mul_le_mul_of_nonneg_right hCEA hy)
  have hOldRows (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      U^q/A ≤ Ω (b,v) ∧ Ω (b,v) ≤ A*U^q ∧
      derivWithin (fun v => r (b,v)) S v ≤ A*U^(q+2) ∧
      |iteratedDerivWithin 2 (fun v => r (b,v)) S v| ≤ A*U^(2*(q+1)+1) ∧
      |iteratedDerivWithin 3 (fun v => r (b,v)) S v| ≤ A*U^(3*(q+1)+1) ∧
      |derivWithin (fun v => Real.log (Ω (b,v))) S v| ≤ A*U^(q+1) ∧
      |iteratedDerivWithin 2 (fun v => Real.log (Ω (b,v))) S v| ≤ A*U^(2*(q+1)) := by
    obtain ⟨_,_,hr,hΩl,hΩu,hωr⟩ := hRows (b,v) ⟨⟨hab.le,hb⟩,hv⟩
    refine ⟨?_,hΩu.trans (mul_le_mul_of_nonneg_right hCEA (by positivity)),?_,?_,?_,?_,?_⟩
    · calc
        U^q/A = A⁻¹*U^q := by ring
        _ ≤ CE⁻¹*U^q := mul_le_mul_of_nonneg_right hInv (by positivity)
        _ ≤ Ω (b,v) := hΩl
    · rw [hr₁ v (hsub hv)]
      have hrj := hr 1 (by omega)
      simp only [Function.iterate_one,Nat.cast_one,one_mul] at hrj
      have hrj' : |partialV D r (b,v)| ≤ CE*U^(q+2) := by
        convert hrj using 1
        congr 2
        ring
      exact (le_abs_self _).trans (mono hrj' (by positivity))
    · rw [jet (by omega : 2 ≤ 4) hBackground.2.2.2.1 v (hsub hv)]
      exact mono (hr 2 (by omega)) (by positivity)
    · rw [jet (by omega : 3 ≤ 4) hBackground.2.2.2.1 v (hsub hv)]
      exact mono (hr 3 (by omega)) (by positivity)
    · have heq := jet (by omega : 1 ≤ 3) hω v (hsub hv)
      simp only [Function.iterate_one,iteratedDerivWithin_one] at heq
      rw [heq]
      simpa only [Nat.cast_one,one_mul,Function.iterate_one] using
        mono (hωr 1 (by constructor <;> omega)) (by positivity)
    · rw [jet (by omega : 2 ≤ 3) hω v (hsub hv)]
      exact mono (hωr 2 (by constructor <;> omega)) (by positivity)
  have hLower (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      U^(q+2)/A ≤ derivWithin (fun v => r (b,v)) S v := by
    have hqL := (hRows (b,v) ⟨⟨hab.le,hb⟩,hv⟩).2.1
    rw [hr₁ v (hsub hv)]
    calc
      U^(q+2)/A = A⁻¹*U^(q+2) := by ring
      _ ≤ κ/4*U^(q+2) := mul_le_mul_of_nonneg_right hInvκ (by positivity)
      _ ≤ partialV D r (b,v) := hqL
  have hCutoff : U = (2 : ℝ)^(-1/ε) := by
    change |Elem.uEps ε| = _
    rw [Elem.abs_uEps]
    congr 1
    ring
  let γ := fun v => Gt36.bondiGamma D Ω r (b,v)
  let R := fun v => r (b,v)
  let ω := fun v => Real.log (Ω (b,v))
  let l := fun v => ω v-Real.log (derivWithin R S v)
  have hγ : ContDiffOn ℝ 3 γ S :=
    (slice hBackground.2.2.1).div
      (slice (Calc.contDiffOn_partialV hBackground.2.1 hBackground.2.2.2.1))
      (fun v hv => (hSlope (b,v) (hmap hv)).ne')
  have hγpos (v : ℝ) (hv : v ∈ S) : 0 < γ v :=
    div_pos (hBackground.2.2.2.2.2.1 (b,v) (hmap hv)) (hSlope (b,v) (hmap hv))
  have hBase (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      (2/A^2)*U^(q+2) ≤ 2*U^q/γ v ∧ 2*U^q/γ v ≤ (2*A^2)*U^(q+2) := by
    obtain ⟨hΩl,hΩu,hru,_,_,_,_⟩ := hOldRows v hv
    have hh := coordinateIntegrand_base_bounds hA0 hU hΩl hΩu (hLower v hv) hru
    simpa only [γ,Gt36.bondiGamma,hr₁ v (hsub hv)] using hh
  obtain ⟨_,hDerivs⟩ := backgroundLogGamma_derivatives hS
    (slice hBackground.2.2.2.1) (slice hω) hPositive
  have heq : EqOn (fun v => Real.log (γ v)) l S := by
    intro v hv
    dsimp only [γ,Gt36.bondiGamma,l,ω]
    rw [hr₁ v hv]
    exact Real.log_div (hBackground.2.2.2.2.2.1 (b,v) (hmap hv)).ne'
      (hSlope (b,v) (hmap hv)).ne'
  have hTwo : U^(2*(q+1)) = (U^(q+1))^2 := by
    rw [mul_comm (2 : ℝ) (q+1),Real.rpow_mul hU.le,Real.rpow_two]
  have hOne : U^(q+2) = U*U^(q+1) := by
    rw [show q+2 = 1+(q+1) by ring,Real.rpow_add hU,Real.rpow_one]
  have hPower (j : ℕ) : U^((j : ℝ)*(q+1)+1) = U*(U^(q+1))^j := by
    rw [Real.rpow_add hU,mul_comm (j : ℝ) (q+1),
      Real.rpow_mul_natCast hU.le,Real.rpow_one,mul_comm]
  have hLog (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      |derivWithin (fun v => Real.log (γ v)) S v| ≤ 2*A^2*U^(q+1) ∧
      |iteratedDerivWithin 2 (fun v => Real.log (γ v)) S v| ≤ 3*A^4*U^(2*(q+1)) := by
    obtain ⟨_,_,_,hr₂,hr₃,hω₁,hω₂⟩ := hOldRows v hv
    have hvS := hsub hv
    have hlow : U*U^(q+1)/A ≤ derivWithin R S v := by
      simpa only [hOne] using hLower v hv
    have hr₂' : |iteratedDerivWithin 2 R S v| ≤ A*U*(U^(q+1))^2 := by
      have hp : U^(2*(q+1)+1) = U*(U^(q+1))^2 := by
        simpa only [Nat.cast_ofNat] using hPower 2
      simpa only [hp,mul_assoc] using hr₂
    have hr₃' : |iteratedDerivWithin 3 R S v| ≤ A*U*(U^(q+1))^3 := by
      have hp : U^(3*(q+1)+1) = U*(U^(q+1))^3 := by
        simpa only [Nat.cast_ofNat] using hPower 3
      simpa only [hp,mul_assoc] using hr₃
    have hω₂' : |iteratedDerivWithin 2 ω S v| ≤ A*(U^(q+1))^2 := by
      simpa only [hTwo] using hω₂
    have hbds := backgroundLogGamma_bounds hA hU
      (Real.rpow_pos_of_pos hU (q+1)) hlow hr₂' hr₃' hω₁ hω₂'
    rw [derivWithin_congr heq (heq hvS),iteratedDerivWithin_congr heq hvS,
      (hDerivs v hvS).1,(hDerivs v hvS).2,hTwo]
    exact hbds
  exact powerCoordinate_jacobian (hlo ε he) hV₀ he.1 he1 hq hq1 hA hCutoff
    hγ hγpos hBase hLog


/-- Graph node P66-TRANS (P66-CLOSE §3), at the same admissible cutoff.
The full outgoing scalar, lapse and radius transfer uses the B0 exterior
slope and the chart at that epsilon. -/
theorem coneData_at_prescribedCutoff
    : ∀ {CE κ q : ℝ}, 0 < CE → 0 < κ → 0 ≤ q → q ≤ 1 →
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    let K := 38*κJ^3*A^4
    ∀ {a V₀ ε₀ Λ : ℝ}, a < 0 → 0 < V₀ → 0 < ε₀ →
    ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {lo : ℝ → ℝ},
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (Ico a (0 : ℝ) ×ˢ Icc 0 V₀ ⊆ D) →
    (∀ p ∈ D, 0 < partialV D r p) →
    (∀ ε ∈ Ioo 0 ε₀, lo ε ≤ 0) →
    (∀ ε ∈ Ioo 0 ε₀, a < Elem.uEps ε →
      MapsTo (fun v => (Elem.uEps ε,v)) (Icc (lo ε) V₀) D) →
    ∀ (_hPureRows : ∀ p ∈ Ico a (0 : ℝ) ×ˢ Icc 0 V₀,
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV D)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      κ/4*|p.1|^(q+2) ≤ partialV D r p ∧
      (∀ i ≤ 4, |((partialV D)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)))),
    ∀ ε ∈ Ioo 0 ε₀, ε ≤ 1 → a < Elem.uEps ε →
    let b := Elem.uEps ε
    let F := fun v => ∫ t in (0 : ℝ)..v,
      (2*|b|^q/Gt36.bondiGamma D Ω r (b,t))^(ε*(2-ε))
    let W := F V₀
    let V := Function.invFunOn F (Icc (lo ε) V₀)
    let β := q+1
    let shift := -ε*q*(2-ε)*Real.log |b|
    let φL := fun w => (1-ε)*φ (b,V w)
    let ωL := fun w => shift+Real.log (Ω (b,V w))
    let rL := fun w => r (b,V w)
    let CL := 5*K^3*CE
    let ψ := exteriorPsi φL (fun j => iteratedDerivWithin j φL (Icc 0 W) 0)
    ContDiffOn ℝ 3 φL (Icc 0 W) ∧ ContDiffOn ℝ 3 ωL (Icc 0 W) ∧
    ContDiffOn ℝ 4 rL (Icc 0 W) ∧
    ∀ w ∈ Icc 0 W,
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ωL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j rL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β+1)) ∧
      (κ/4)/K*|b|^(β+1) ≤ derivWithin rL (Icc 0 W) w ∧
      derivWithin rL (Icc 0 W) w ≤ K*CE*|b|^(β+1) ∧
      iteratedDerivWithin 2 rL (Icc 0 W) w =
        derivWithin ωL (Icc 0 W) w*derivWithin rL (Icc 0 W) w-
          rL w*(derivWithin φL (Icc 0 W) w)^2 ∧
      (|ψ w| ≤ CL*w^3*|b|^(3*β) ∧
        |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|b|^(3*β) ∧
        |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|b|^(3*β)) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j ωL (Icc 0 W) w-iteratedDerivWithin j ωL (Icc 0 W) 0| ≤
          CL*w*|b|^(((j : ℝ)+1)*β)) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) rL (Icc 0 W) w-iteratedDerivWithin (i+1) rL (Icc 0 W) 0| ≤
          CL*w*|b|^(((i : ℝ)+2)*β+1)) := by
  intro CE κ q hCE hκ hq hq1
  dsimp only
  let A := max (max CE (4/κ)) 1
  have hA : 1 ≤ A := le_max_right _ _
  let κJ := 128*A^2
  let K := 38*κJ^3*A^4
  have hA0 : 0 < A := by linarith
  have hκJ : 1 ≤ κJ := by dsimp [κJ]; nlinarith [sq_nonneg (A-1)]
  have hK : 1 ≤ K := by
    dsimp [K]
    nlinarith [one_le_pow₀ hκJ (n := 3),one_le_pow₀ hA (n := 4)]
  have hJ1 : κJ ≤ K := by
    have ht := one_le_pow₀ hκJ (n := 2)
    have ha := one_le_pow₀ hA (n := 4)
    dsimp [K]
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ κJ by linarith),
      mul_le_mul_of_nonneg_left ha (show 0 ≤ κJ^3 by positivity)]
  have hJ2 : 4*κJ^2*A^2 ≤ K := by
    have ha : A^2 ≤ A^4 := pow_le_pow_right₀ hA (by omega)
    have hk : κJ^2 ≤ κJ^3 := pow_le_pow_right₀ hκJ (by omega)
    have h := mul_le_mul hk ha (by positivity) (by positivity)
    dsimp [K]
    nlinarith [h, mul_nonneg (show 0 ≤ κJ^3 by positivity) (show 0 ≤ A^4 by positivity)]
  have hJ3 : 22*κJ^3*A^4 ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (show 0 ≤ κJ^3 by positivity) (show 0 ≤ A^4 by positivity)]
  intro a V₀ ε₀ Λ ha hV₀ hε₀ D Ω r φ lo hBackground hExt hSlope hlo hMap hRows
  have hCE1 : 1 ≤ CE := by
    obtain ⟨_,_,_,hΩL,hΩU,_⟩ :=
      hRows (a,0) ⟨⟨le_rfl,ha⟩,⟨le_rfl,hV₀.le⟩⟩
    have hp : 0 < |a|^q := Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) q
    have hh : CE⁻¹ ≤ CE := (mul_le_mul_iff_left₀ hp).mp (hΩL.trans hΩU)
    by_contra hc
    have hlt : CE < 1 := lt_of_not_ge hc
    have hInv : 1 ≤ CE⁻¹ := (one_le_inv₀ hCE).mpr hlt.le
    exact (not_lt_of_ge (hInv.trans hh)) hlt
  intro ε he he1 hab
  have hJac := p66Jac_at_prescribedCutoff hCE1 hκ hq hq1 ha hV₀ hε₀
    hBackground hSlope hlo hMap hRows ε he he1 hab
  let b := Elem.uEps ε
  let S := Icc (lo ε) V₀
  let γ := fun v => Gt36.bondiGamma D Ω r (b,v)
  let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
  let W := F V₀
  let V := Function.invFunOn F S
  have hb : b < 0 := Elem.uEps_neg he.1
  have hbabs : 0 < |b| := abs_pos.mpr hb.ne
  have hbase : 0 < 2*|b|^q := mul_pos (by norm_num) (Real.rpow_pos_of_pos hbabs _)
  have hbD : b ∈ Ico a (0 : ℝ) := ⟨hab.le,hb⟩
  let Q := Icc a b ×ˢ Icc (0 : ℝ) V₀
  have hT : UniqueDiffOn ℝ (Icc (0 : ℝ) V₀) := uniqueDiffOn_Icc hV₀
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod hT
  have hQD : Q ⊆ D := fun p hp => hExt ⟨⟨hp.1.1,hp.1.2.trans_lt hb⟩,hp.2⟩
  have hSol := Model2.isDoubleNullSolution_mono hBackground hQD hQ
  have hRPartial (p : ℝ × ℝ) (hp : p ∈ Q) : partialV Q r p = partialV D r p :=
    Model2.partialV_subset hQD hQ hp
      (hBackground.2.2.2.1.differentiableOn (by norm_num) p (hQD hp))
  have hPos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < partialV Q r p := by
    rw [hRPartial p hp]
    exact hSlope p (hQD hp)
  have jet {j k : ℕ} {f : ℝ × ℝ → ℝ} (hj : j ≤ k)
      (hf : ContDiffOn ℝ k f D) (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      iteratedDerivWithin j (fun v => f (b,v)) (Icc 0 V₀) v =
        ((partialV D)^[j] f) (b,v) :=
    sourceSlice_partialV_jets hBackground.2.1 hT
      (fun _ hv => hExt ⟨hbD,hv⟩) hf j hj v hv
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hBackground.2.2.1.log (fun p hp => (hBackground.2.2.2.2.2.1 p hp).ne')
  have hLocalRows (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      (∀ j ∈ Icc (1 : ℕ) 3,
        |iteratedDerivWithin j (fun v => φ (b,v)) (Icc 0 V₀) v| ≤ CE*|b|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |iteratedDerivWithin j (fun v => Real.log (Ω (b,v))) (Icc 0 V₀) v| ≤ CE*|b|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |iteratedDerivWithin j (fun v => r (b,v)) (Icc 0 V₀) v| ≤ CE*|b|^((j : ℝ)*(q+1)+1)) ∧
      κ/4*|b|^((q+1)+1) ≤ derivWithin (fun v => r (b,v)) (Icc 0 V₀) v := by
    obtain ⟨hf,_,hr,_,_,hωr⟩ := hRows (b,v) ⟨hbD,hv⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro j hj
      rw [jet hj.2 hBackground.2.2.2.2.1 v hv]
      exact hf j hj
    · intro j hj
      rw [jet hj.2 hω v hv]
      exact hωr j hj
    · intro j hj
      rw [jet (hj.2.trans (by omega)) hBackground.2.2.2.1 v hv]
      exact hr j (hj.2.trans (by omega))
    · have heq := jet (show 1 ≤ 4 by omega) hBackground.2.2.2.1 v hv
      simp only [Function.iterate_one,iteratedDerivWithin_one] at heq
      rw [heq]
      rw [show q+1+1 = q+2 by ring]
      exact (hRows (b,v) ⟨hbD,hv⟩).2.1
  obtain ⟨hF,hV,hWidth,hMapV,hJ⟩ := hJac
  have hW : 0 < W := (mul_pos (by positivity : 0 < κJ⁻¹) hV₀).trans_le hWidth.1
  have hSlice := hMap ε he hab
  have hOld : UniqueDiffOn ℝ S := uniqueDiffOn_Icc ((hlo ε he).trans_lt hV₀)
  have hγ : ContDiffOn ℝ 3 γ S :=
    ((Gt36.gt36_forward_regularity hBackground hSlope).2.1).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hSlice
  have hγpos (v : ℝ) (hv : v ∈ S) : 0 < γ v :=
    div_pos (hBackground.2.2.2.2.2.1 _ (hSlice hv)) (hSlope _ (hSlice hv))
  obtain ⟨hF0,_,_,_,_,hLeft,_,_,hForward,_⟩ :=
    powerCoordinate_chart (hlo ε he) hV₀ hbase
      hγ hγpos (s := ε*(2-ε))
  have hFLo : F (lo ε) ≤ 0 := by
    have hmono : MonotoneOn F S := by
      apply (strictMonoOn_of_deriv_pos (convex_Icc (lo ε) V₀) hF.continuousOn ?_).monotoneOn
      intro v hv
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv),
        hForward v (interior_subset hv)]
      exact Real.rpow_pos_of_pos (div_pos hbase (hγpos v (interior_subset hv))) _
    rw [← hF0]
    exact hmono (left_mem_Icc.mpr ((hlo ε he).trans hV₀.le))
      ⟨hlo ε he,hV₀.le⟩ (hlo ε he)
  have hS : UniqueDiffOn ℝ (Icc (F (lo ε)) W) := uniqueDiffOn_Icc (hFLo.trans_lt hW)
  have hP : UniqueDiffOn ℝ (Icc (0 : ℝ) W) := uniqueDiffOn_Icc hW
  have hjets (j : ℕ) (hj : j ≤ 4) (w : ℝ) (hw : w ∈ Icc 0 W) :
      iteratedDerivWithin j V (Icc 0 W) w =
        iteratedDerivWithin j V (Icc (F (lo ε)) W) w :=
    intervalJets_subset (Icc_subset_Icc hFLo le_rfl) hP hS
      (hV.of_le (by exact_mod_cast hj)) hw
  have hLog : ContDiffOn ℝ 3 (fun v => Real.log (γ v)) S :=
    hγ.log (fun v hv => (hγpos v hv).ne')
  have hLogJet (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      derivWithin (fun v => Real.log (γ v)) (Icc 0 V₀) v =
        derivWithin (fun v => Real.log (γ v)) S v := by
    simpa only [iteratedDerivWithin_one] using intervalJets_subset
      (Icc_subset_Icc (hlo ε he) le_rfl) hT hOld (hLog.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hv
  have hGamma : EqOn
      (fun v => Real.log (Gt36.bondiGamma Q Ω r (b,v)))
      (fun v => Real.log (Gt36.bondiGamma D Ω r (b,v))) (Icc 0 V₀) := by
    intro v hv
    simp only [Gt36.bondiGamma,hRPartial (b,v) ⟨right_mem_Icc.mpr hab.le,hv⟩]
  have hLocalJac : ContDiffOn ℝ 4 (V) (Icc 0 (W)) ∧
      MapsTo (V) (Icc 0 (W)) (Icc 0 V₀) ∧
      ∀ w ∈ Icc 0 (W),
        K⁻¹ ≤ derivWithin (V) (Icc 0 (W)) w ∧
        derivWithin (V) (Icc 0 (W)) w ≤ K ∧
        |iteratedDerivWithin 2 (V) (Icc 0 (W)) w| ≤ K*|b|^(q+1) ∧
        |iteratedDerivWithin 3 (V) (Icc 0 (W)) w| ≤ K*|b|^(2*(q+1)) ∧
        iteratedDerivWithin 2 (V) (Icc 0 (W)) w =
          ε*(2-ε)*(derivWithin (V) (Icc 0 (W)) w)^2 *
            derivWithin (fun v => Real.log (Gt36.bondiGamma Q Ω r (b,v)))
              (Icc 0 V₀) (V w) := by
    refine ⟨hV.mono (Icc_subset_Icc hFLo le_rfl),hMapV,?_⟩
    intro w hw
    obtain ⟨hloJ,hlJ,huJ,hid₂,hb₂,hid₃,hb₃⟩ := hJ w hw
    have hj₁ := hjets 1 (by omega) w hw
    simp only [iteratedDerivWithin_one] at hj₁
    rw [hj₁,hjets 2 (by omega) w hw,hjets 3 (by omega) w hw]
    refine ⟨(inv_le_inv₀ (by linarith : 0 < K) (by linarith : 0 < κJ)).mpr hJ1 |>.trans
      (hloJ.trans hlJ),huJ.trans hJ1,?_,?_,?_⟩
    · calc
        _ ≤ 4*ε*κJ^2*A^2*|b|^(q+1) := hb₂
        _ ≤ 4*1*κJ^2*A^2*|b|^(q+1) := by gcongr
        _ = (4*κJ^2*A^2)*|b|^(q+1) := by ring
        _ ≤ K*|b|^(q+1) := mul_le_mul_of_nonneg_right hJ2 (Real.rpow_nonneg (abs_nonneg b) _)
    · calc
        _ ≤ 22*ε*κJ^3*A^4*|b|^(2*(q+1)) := hb₃
        _ ≤ 22*1*κJ^3*A^4*|b|^(2*(q+1)) := by gcongr
        _ = (22*κJ^3*A^4)*|b|^(2*(q+1)) := by ring
        _ ≤ K*|b|^(2*(q+1)) := mul_le_mul_of_nonneg_right hJ3 (Real.rpow_nonneg (abs_nonneg b) _)
    · rw [derivWithin_congr hGamma (hGamma (hMapV hw))]
      rw [hLogJet _ (hMapV hw)]
      exact hid₂
  exact exteriorRegionEpsilonProposition_coneDataHypotheses_of_inputs hab hb hV₀ hW
    (by linarith) hK he.1.le he1 hSol hPos hLocalRows hLocalJac


end CriticalCollapse.P66ExtA
