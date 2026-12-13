module

public import CriticalCollapse.Proofs.P66ExtB.ActualJacobian
public import CriticalCollapse.Proofs.P66ExtB.Corner
public import CriticalCollapse.Proofs.P66ExtB.UniformSmallness
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Paste1D.Paste1D

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-JAC (P66-CLOSE §2): the actual integral chart, uniformly
for the exponential cutoff after fixing the background cone. The named
P51E3-lambda0 premise retains H1-H13 on every restricted exterior cone;
B0-EXTPOS retains both the lower bound and strict positivity on each
admissibly small restricted cone. The full scalar/log-lapse/radius
jet-matching conclusion is retained. Both background sides are classical
solutions; the negative side has the source positive radial slope.
The constant A is fixed before the cone and epsilon. -/
theorem p66Jac_of_inputs {CE κ q α Uκ : ℝ}
    (hCE : 1 ≤ CE) (hκ : 0 < κ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hUκ : 0 < Uκ) :
    let A := max (max CE (4/κ)) 1
    ∀ (a V₀ ε₀ Λ : ℝ), a < 0 → 0 < V₀ → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (vneg : ℝ → ℝ),
    let I := Ico a (0 : ℝ)
    let D := I ×ˢ Icc 0 V₀
    let N := fun ε => Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ ε ∈ Ioo 0 ε₀, vneg ε < 0) →
    (∀ ε ∈ Ioo 0 ε₀, IsDoubleNullSolution 3 Λ (N ε) Ω r φ) →
    (∀ ε ∈ Ioo 0 ε₀, ∀ p ∈ N ε, 0 < partialV (N ε) r p) →
    ∀ (_hP51E3Lambda0 : ∀ a₁ ∈ I,
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q,
      CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
      CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU Q φ p| ∧
      |partialU Q φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialU Q r p+1/2| ≤ CE*|p.1|^(q+1) ∧
      |partialV Q r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-α) ∧
      (∀ i ≤ 4, |((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 4, |partialU Q ((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU Q Ω p| ≤ CE*|p.1|^(q-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤
          CE*|p.1|^((j : ℝ)*(q+1)-1))),
    ∀ (_hB0Extpos : ∀ a₁ ∈ I, |a₁| ≤ Uκ →
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q, κ/4*|p.1|^(q+2) ≤ partialV Q r p ∧
        0 < partialV Q r p),
    ∀ (_hJetMatching : ∀ ε ∈ Ioo 0 ε₀, ∀ u ∈ Icc a (Elem.uEps ε),
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV (N ε))^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV (N ε))^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV (N ε))^[j] r) (u,0))),
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      let u := Elem.uEps ε
      let U := |u|
      let S := Icc (vneg ε) V₀
      let γ := fun v => Ω (u,v) / derivWithin (fun v => r (u,v)) S v
      let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^(ε*(2-ε))
      let T := Icc (F (vneg ε)) (F V₀)
      let V := Function.invFunOn F S
      let l := fun v => Real.log (γ v)
      let κJ := 128*A^2
      u ∈ I ∧ ε < ε₀ ∧ F 0 = 0 ∧ F (vneg ε) < F V₀ ∧ F '' S = T ∧
      ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
      LeftInvOn V F S ∧ RightInvOn V F T ∧
      MapsTo V (Icc 0 (F V₀)) (Icc 0 V₀) ∧
      κJ⁻¹*V₀ ≤ F V₀ ∧ F V₀ ≤ κJ*V₀ ∧
      ContDiffOn ℝ 4 (fun v => r (u,v)) S ∧ ContDiffOn ℝ 3 l S ∧
      ∀ w ∈ Icc 0 (F V₀),
        let J := derivWithin V T w
        κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ J ∧ J ≤ κJ ∧
        iteratedDerivWithin 2 V T w = ε*(2-ε)*J^2*derivWithin l S (V w) ∧
        |iteratedDerivWithin 2 V T w| ≤ 4*ε*κJ^2*A^2*U^(q+1) ∧
        iteratedDerivWithin 3 V T w = ε*(2-ε)*J^3*
          (2*(ε*(2-ε))*(derivWithin l S (V w))^2+iteratedDerivWithin 2 l S (V w)) ∧
        |iteratedDerivWithin 3 V T w| ≤ 22*ε*κJ^3*A^4*U^(2*(q+1)) := by
  dsimp only
  let A := max (max CE (4/κ)) 1
  have hA : 1 ≤ A := le_max_right _ _
  have hCEA : CE ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hκA : 4/κ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA0 : 0 < A := by linarith
  intro a V₀ ε₀ Λ ha hV₀ hε₀ Ω r φ vneg hPos hvnegAll hNegAll hNegSlopeAll hP51 hB0 hMatchAll
  let I := Ico a (0 : ℝ)
  let D := I ×ˢ Icc (0 : ℝ) V₀
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Ico a 0
  have hT : UniqueDiffOn ℝ (Icc (0 : ℝ) V₀) := uniqueDiffOn_Icc hV₀
  have hωPos : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hPos.2.2.1.log (fun p hp => (hPos.2.2.2.2.2.1 p hp).ne')
  obtain ⟨δ,hδ,hcut⟩ := cutoff_uniform_threshold
    (lt_min (abs_pos.mpr ha.ne) hUκ) hε₀
  refine ⟨δ,hδ.1,?_⟩
  intro ε hε
  obtain ⟨he,he1,huSmall⟩ := hcut ε hε
  let u := Elem.uEps ε
  let U := |u|
  have hu0 : u < 0 := Elem.uEps_neg he.1
  have hau : a < u := by
    have ht := huSmall.trans_le (min_le_left _ _)
    rw [abs_of_neg hu0,abs_of_neg ha] at ht
    linarith
  have huI : u ∈ I := ⟨hau.le,hu0⟩
  have huN : u ∈ Icc a u := ⟨hau.le,le_rfl⟩
  let N := Icc a u ×ˢ Icc (vneg ε) (0 : ℝ)
  let S := Icc (vneg ε) V₀
  have hvneg := hvnegAll ε he
  have hNeg := hNegAll ε he
  have hNegSlope := hNegSlopeAll ε he
  have hMatch := hMatchAll ε he
  have hN : UniqueDiffOn ℝ (Icc (vneg ε) (0 : ℝ)) := uniqueDiffOn_Icc hvneg
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (hvneg.trans hV₀)
  have hωNeg : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) N :=
    hNeg.2.2.1.log (fun p hp => (hNeg.2.2.2.2.2.1 p hp).ne')
  have huκ : |u| ≤ Uκ := huSmall.le.trans (min_le_right _ _)
  have hRows := hP51 a ⟨le_rfl,ha⟩
  have slice {k : ℕ} {I' J : Set ℝ} {f : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ k f (I' ×ˢ J)) (hu : u ∈ I') :
      ContDiffOn ℝ k (fun v => f (u,v)) J :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hv => ⟨hu,hv⟩)
  have jets {k : ℕ} {f : ℝ × ℝ → ℝ}
      (hp : ContDiffOn ℝ k f D) (hn : ContDiffOn ℝ k f N)
      (hm : ∀ j ≤ k, ((partialV D)^[j] f) (u,0) = ((partialV N)^[j] f) (u,0)) :
      ContDiffOn ℝ k (fun v => f (u,v)) S := by
    apply Paste1D.bpChi_paste1D k (slice hn huN) (slice hp huI)
    intro j hj
    rw [← GGGou2.iterate_partialV_edge hN hNeg.2.1 huN j
      (hn.of_le (by exact_mod_cast hj)) 0 ⟨hvneg.le,le_rfl⟩,
      ← GGGou2.iterate_partialV_edge hT hPos.2.1 huI j
        (hp.of_le (by exact_mod_cast hj)) 0 ⟨le_rfl,hV₀.le⟩]
    exact (hm j hj).symm
  have hr : ContDiffOn ℝ 4 (fun v => r (u,v)) S :=
    jets hPos.2.2.2.1 hNeg.2.2.2.1 (hMatch u huN).2.2
  have hω : ContDiffOn ℝ 3 (fun v => Real.log (Ω (u,v))) S :=
    jets hωPos hωNeg (hMatch u huN).2.1
  have hΩpos (v : ℝ) (hv : v ∈ S) : 0 < Ω (u,v) := by
    by_cases hv0 : v ≤ 0
    · exact hNeg.2.2.2.2.2.1 (u,v) ⟨huN,hv.1,hv0⟩
    · exact hPos.2.2.2.2.2.1 (u,v) ⟨huI,(le_of_not_ge hv0),hv.2⟩
  have hΩ : ContDiffOn ℝ 3 (fun v => Ω (u,v)) S :=
    hω.exp.congr (fun v hv => (Real.exp_log (hΩpos v hv)).symm)
  have posJet (j : ℕ) (hj : j ≤ 4) (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      iteratedDerivWithin j (fun v => r (u,v)) S v = ((partialV D)^[j] r) (u,v) := by
    rw [← intervalJets_subset (Icc_subset_Icc hvneg.le le_rfl) hT hS
      (hr.of_le (by exact_mod_cast hj)) hv]
    exact (GGGou2.iterate_partialV_edge hT hPos.2.1 huI j
      (hPos.2.2.2.1.of_le (by exact_mod_cast hj)) v hv).symm
  have negJet (v : ℝ) (hv : v ∈ Icc (vneg ε) 0) :
      derivWithin (fun v => r (u,v)) S v = partialV N r (u,v) := by
    have h := intervalJets_subset (Icc_subset_Icc le_rfl hV₀.le) hN hS
      (hr.of_le (by norm_num) : ContDiffOn ℝ 1 (fun v => r (u,v)) S) hv
    have h' := GGGou2.iterate_partialV_edge hN hNeg.2.1 huN 1
      (hNeg.2.2.2.1.of_le (by norm_num)) v hv
    simpa only [iteratedDerivWithin_one,Function.iterate_one] using h.symm.trans h'.symm
  let Q := Ico u (0 : ℝ) ×ˢ Icc (0 : ℝ) V₀
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ico u 0).prod hT
  have hQD : Q ⊆ D := fun p hp => ⟨⟨hau.le.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have slope (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      κ/4*U^(q+2) ≤ derivWithin (fun v => r (u,v)) S v ∧
      0 < derivWithin (fun v => r (u,v)) S v := by
    have hb := hB0 u huI huκ (u,v) ⟨⟨le_rfl,hu0⟩,hv⟩
    rw [Model2.partialV_subset hQD hQ ⟨⟨le_rfl,hu0⟩,hv⟩
      (hPos.2.2.2.1.differentiableOn (by norm_num) (u,v) ⟨huI,hv⟩)] at hb
    have hj := posJet 1 (by omega) v hv
    simp only [iteratedDerivWithin_one,Function.iterate_one] at hj
    rwa [← hj] at hb
  have hrpos (v : ℝ) (hv : v ∈ S) : 0 < derivWithin (fun v => r (u,v)) S v := by
    by_cases hv0 : v ≤ 0
    · rw [negJet v ⟨hv.1,hv0⟩]
      exact hNegSlope (u,v) ⟨huN,hv.1,hv0⟩
    · exact (slope v ⟨(le_of_not_ge hv0),hv.2⟩).2
  have hLower (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      U^(q+2)/A ≤ derivWithin (fun v => r (u,v)) S v := by
    have hInv : 1/A ≤ κ/4 := by
      apply (div_le_iff₀ hA0).mpr
      have ht := (div_le_iff₀ hκ).mp hκA
      nlinarith
    calc
      _ = (1/A)*U^(q+2) := by ring
      _ ≤ (κ/4)*U^(q+2) := mul_le_mul_of_nonneg_right hInv (by positivity)
      _ ≤ _ := (slope v hv).1
  have hBackgroundRows (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      U^q/A ≤ Ω (u,v) ∧ Ω (u,v) ≤ A*U^q ∧
      derivWithin (fun v => r (u,v)) S v ≤ A*U^(q+2) ∧
      |iteratedDerivWithin 2 (fun v => r (u,v)) S v| ≤ A*U^(2*(q+1)+1) ∧
      |iteratedDerivWithin 3 (fun v => r (u,v)) S v| ≤ A*U^(3*(q+1)+1) ∧
      |derivWithin (fun v => Real.log (Ω (u,v))) S v| ≤ A*U^(q+1) ∧
      |iteratedDerivWithin 2 (fun v => Real.log (Ω (u,v))) S v| ≤ A*U^(2*(q+1)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hrRows,_,hΩl,hΩu,_,hωRows,_⟩ := hRows (u,v) ⟨huI,hv⟩
    have hdiv : U^q/A ≤ CE⁻¹*U^q := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hA0 (show 0 < CE by linarith)).mpr hCEA) (by positivity)
    have rad (j : ℕ) (hj : j ≤ 4) := posJet j hj v hv
    have logj (j : ℕ) (hj : j ≤ 3) :
        iteratedDerivWithin j (fun v => Real.log (Ω (u,v))) S v =
          ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,v) := by
      rw [← intervalJets_subset (Icc_subset_Icc hvneg.le le_rfl) hT hS
        (hω.of_le (by exact_mod_cast hj)) hv]
      exact (GGGou2.iterate_partialV_edge hT hPos.2.1 huI j
        (hωPos.of_le (by exact_mod_cast hj)) v hv).symm
    have hRad1 := rad 1 (by omega)
    have hLog1 := logj 1 (by omega)
    simp only [iteratedDerivWithin_one,Function.iterate_one] at hRad1 hLog1
    refine ⟨hdiv.trans hΩl,hΩu.trans ?_,?_,?_,?_,?_,?_⟩
    · exact mul_le_mul_of_nonneg_right hCEA (by positivity)
    · rw [hRad1]
      exact (le_abs_self _).trans ((hrRows 1 (by omega)).trans (by
        simpa only [Nat.cast_one,one_mul,add_assoc,show (1 : ℝ)+1 = 2 by norm_num] using
          mul_le_mul_of_nonneg_right hCEA (Real.rpow_nonneg (abs_nonneg u) (q+2))))
    · rw [rad 2 (by omega)]
      exact (hrRows 2 (by omega)).trans (mul_le_mul_of_nonneg_right hCEA (by positivity))
    · rw [rad 3 (by omega)]
      exact (hrRows 3 (by omega)).trans (mul_le_mul_of_nonneg_right hCEA (by positivity))
    · rw [hLog1]
      exact (hωRows 1 (by norm_num)).trans (by
        simpa only [Nat.cast_one,one_mul] using
          mul_le_mul_of_nonneg_right hCEA (Real.rpow_nonneg (abs_nonneg u) (q+1)))
    · rw [logj 2 (by omega)]
      exact (hωRows 2 (by norm_num)).trans (mul_le_mul_of_nonneg_right hCEA (by positivity))
  have hUeq : U = (2 : ℝ)^(-1/ε) := by
    dsimp [U,u,Elem.uEps]
    rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    congr 1
    ring
  obtain ⟨hF,hV,hWidth,hMap,hJ⟩ := actualCoordinate_jacobian hA hvneg.le hV₀
    he.1 he1 hq hq1 hUeq hΩ hr hΩpos hrpos hBackgroundRows hLower
  let γ := fun v => Ω (u,v)/derivWithin (fun v => r (u,v)) S v
  have hγ : ContDiffOn ℝ 3 γ S := hΩ.div
    (hr.derivWithin hS (by norm_num)) (fun v hv => (hrpos v hv).ne')
  have hγpos (v : ℝ) (hv : v ∈ S) : 0 < γ v := div_pos (hΩpos v hv) (hrpos v hv)
  obtain ⟨hF0,hab,hImage,_,_,hLeft,hRight,_,_,_,_⟩ :=
    powerCoordinate_chart (k := 2*U^q) hvneg.le hV₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos
      (abs_pos.mpr hu0.ne) q)) hγ hγpos (s := ε*(2-ε))
  exact ⟨huI,he.2,hF0,hab,hImage,hF,hV,hLeft,hRight,hMap,hWidth.1,hWidth.2,hr,hγ.log (fun v hv => (hγpos v hv).ne'),hJ⟩

end CriticalCollapse.P66ExtB
