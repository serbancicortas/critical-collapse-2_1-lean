module

public import CriticalCollapse.Proofs.P66ExtA.ActualJacobian
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices
public import CriticalCollapse.Proofs.P66ExtA.UniformSmallness
public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P66-JAC and
P:exterior-region-epsilon-proposition#tilde-v-extension-bounds
(P66-CLOSE §2; P51-E3-ROWS §1.3): construct the actual integral chart
and inverse from the full H1–H13 conclusion on the background exterior.
All J0/J2/J3/J4/W clauses, including both exact higher identities and
the sharp coefficients 4 and 22, follow on one epsilon interval.
The background may have a nonrectangular domain across zero. Its actual
frozen transverse jets are identified with the closed-slice derivatives.
A=max(CE,4/kappa,1) is fixed before every cone, width and epsilon.
No Jacobian predecessor or consumed-row substitute for P51E3 is assumed. -/
theorem p66Jac_from_full_background_contract
    : ∀ {CE κ q α : ℝ}, 1 ≤ CE → 0 < κ → 0 ≤ q → q ≤ 1 → 0 < 2-α →
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    ∀ {a V₀ ε₀ Λ : ℝ}, a < 0 → 0 < V₀ → 0 < ε₀ →
    ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {lo : ℝ → ℝ},
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, 0 < partialV D r p) →
    (∀ ε ∈ Ioo 0 ε₀, lo ε ≤ 0) →
    (∀ ε ∈ Ioo 0 ε₀, a < Elem.uEps ε →
      MapsTo (fun v => (Elem.uEps ε,v)) (Icc (lo ε) V₀) D) →
    ∀ (_hP51E3Lambda0 : ∀ p ∈ Ico a (0 : ℝ) ×ˢ Icc 0 V₀,
      CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
      CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU D φ p| ∧
      |partialU D φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV D)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU D ((partialV D)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialU D r p+1/2| ≤ CE*|p.1|^(q+1) ∧
      |partialV D r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-α) ∧
      (∀ i ≤ 4, |((partialV D)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 4, |partialU D ((partialV D)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU D Ω p| ≤ CE*|p.1|^(q-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU D ((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤
          CE*|p.1|^((j : ℝ)*(q+1)-1))),
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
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
  intro CE κ q α hCE hκ hq hq1 hα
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
  obtain ⟨U₀,hU₀,hSmall⟩ := finite_power_threshold (fun _ : Unit => CE)
    (fun _ => 2-α) (fun _ => κ/4) (fun _ => hα) (fun _ => by positivity)
  intro a V₀ ε₀ Λ ha hV₀ hε₀ D Ω r φ lo hBackground hSlope hlo hMap hRows
  obtain ⟨δ,hδ,hCut⟩ := cutoff_uniform_threshold
    (lt_min hU₀.1 (abs_pos.mpr ha.ne)) hε₀
  refine ⟨δ,hδ.1,?_⟩
  intro ε hε
  obtain ⟨he,he1,hcut⟩ := hCut ε hε
  let b := Elem.uEps ε
  let U := |b|
  let S := Icc (lo ε) V₀
  have hb : b < 0 := Elem.uEps_neg he.1
  have hU : 0 < U := abs_pos.mpr hb.ne
  have hab : a < b := by
    have hh : |b| < |a| := hcut.trans_le (min_le_right _ _)
    rw [abs_of_neg hb,abs_of_neg ha] at hh
    linarith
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
    obtain ⟨_,_,_,_,_,_,_,_,_,hr,_,hΩl,hΩu,_,hωr,_⟩ := hRows (b,v) ⟨⟨hab.le,hb⟩,hv⟩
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
    obtain ⟨_,_,_,_,_,_,_,_,hrErr,_⟩ := hRows (b,v) ⟨⟨hab.le,hb⟩,hv⟩
    have hs := hSmall U ⟨hU.le,(hcut.trans_le (min_le_left _ _)).le⟩ ()
    have hs' := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hU.le (q+2))
    have hl := (abs_le.mp hrErr).1
    have hqL : κ/4*U^(q+2) ≤ partialV D r (b,v) := by nlinarith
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

/-- Graph node P:exterior-region-epsilon-proposition#tilde-v-extension-bounds
(TeX L.2779–2782): the three printed inverse-coordinate derivative
bounds for the actual source integral, uniformly in epsilon, from the
full background predecessor. Its C is chosen before the cone and data.
No reduced P51E3 premise or assumed P66-JAC equation is used. -/
theorem exteriorRegionEpsilonProposition_tildeVExtensionBounds_from_full_background_contract
    : ∀ {CE κ q α : ℝ}, 1 ≤ CE → 0 < κ → 0 ≤ q → q ≤ 1 → 0 < 2-α →
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    ∃ C > 0, ∀ {a V₀ ε₀ Λ : ℝ}, a < 0 → 0 < V₀ → 0 < ε₀ →
    ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {lo : ℝ → ℝ},
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, 0 < partialV D r p) →
    (∀ ε ∈ Ioo 0 ε₀, lo ε ≤ 0) →
    (∀ ε ∈ Ioo 0 ε₀, a < Elem.uEps ε →
      MapsTo (fun v => (Elem.uEps ε,v)) (Icc (lo ε) V₀) D) →
    ∀ (_hP51E3Lambda0 : ∀ p ∈ Ico a (0 : ℝ) ×ˢ Icc 0 V₀,
      CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
      CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU D φ p| ∧
      |partialU D φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV D)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU D ((partialV D)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialU D r p+1/2| ≤ CE*|p.1|^(q+1) ∧
      |partialV D r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-α) ∧
      (∀ i ≤ 4, |((partialV D)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 4, |partialU D ((partialV D)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU D Ω p| ≤ CE*|p.1|^(q-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU D ((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤
          CE*|p.1|^((j : ℝ)*(q+1)-1))),
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      let b := Elem.uEps ε
      let U := |b|
      let S := Icc (lo ε) V₀
      let γ := fun v => Gt36.bondiGamma D Ω r (b,v)
      let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^(ε*(2-ε))
      let J := Icc (F (lo ε)) (F V₀)
      let V := Function.invFunOn F S
      ContDiffOn ℝ 4 V J ∧
      (κJ⁻¹*V₀ ≤ F V₀ ∧ F V₀ ≤ κJ*V₀) ∧
      ∀ w ∈ Icc 0 (F V₀),
        C⁻¹ ≤ derivWithin V J w ∧ derivWithin V J w ≤ C ∧
        |iteratedDerivWithin 2 V J w| ≤ C*U^(q+1) ∧
        |iteratedDerivWithin 3 V J w| ≤ C*U^(2*(q+1)) := by
  intro CE κ q α hCE hκ hq hq1 hα
  dsimp only
  let A := max (max CE (4/κ)) 1
  let κJ := 128*A^2
  let C := κJ+4*κJ^2*A^2+22*κJ^3*A^4
  have hA : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  have hκJ : 0 < κJ := by dsimp [κJ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hNonneg2 : 0 ≤ 4*κJ^2*A^2 := by positivity
  have hNonneg3 : 0 ≤ 22*κJ^3*A^4 := by positivity
  have hJ1 : κJ ≤ C := by dsimp [C]; linarith
  have hJ2 : 4*κJ^2*A^2 ≤ C := by dsimp [C]; linarith
  have hJ3 : 22*κJ^3*A^4 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro a V₀ ε₀ Λ ha hV₀ hε₀ D Ω r φ lo hBackground hSlope hlo hMap hRows
  obtain ⟨δ,hδ,hJac⟩ := p66Jac_from_full_background_contract
    hCE hκ hq hq1 hα ha hV₀ hε₀ hBackground hSlope hlo hMap hRows
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro ε hε
  have he : ε ∈ Ioo 0 δ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have he1 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨hF,hV,hWidth,hMapV,hJ⟩ := hJac ε he
  refine ⟨hV,hWidth,?_⟩
  intro w hw
  obtain ⟨hloJ,hlJ,huJ,_,hb₂,_,hb₃⟩ := hJ w hw
  refine ⟨(inv_le_inv₀ hC hκJ).mpr hJ1 |>.trans (hloJ.trans hlJ),huJ.trans hJ1,?_,?_⟩
  · calc
      _ ≤ 4*ε*κJ^2*A^2*|Elem.uEps ε|^(q+1) := hb₂
      _ ≤ 4*1*κJ^2*A^2*|Elem.uEps ε|^(q+1) := by gcongr
      _ ≤ C*|Elem.uEps ε|^(q+1) := by
        nlinarith [Real.rpow_nonneg (abs_nonneg (Elem.uEps ε)) (q+1)]
  · calc
      _ ≤ 22*ε*κJ^3*A^4*|Elem.uEps ε|^(2*(q+1)) := hb₃
      _ ≤ 22*1*κJ^3*A^4*|Elem.uEps ε|^(2*(q+1)) := by gcongr
      _ ≤ C*|Elem.uEps ε|^(2*(q+1)) := by
        nlinarith [Real.rpow_nonneg (abs_nonneg (Elem.uEps ε)) (2*(q+1))]

end CriticalCollapse.P66ExtA
