module

public import CriticalCollapse.Proofs.P66ExtA.SourceJacobian
public import CriticalCollapse.Proofs.P66ExtA.ConeContracts

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set
set_option autoImplicit false

/-- Graph nodes P66-TRANS and
P:exterior-region-epsilon-proposition#cone-data-hypotheses
(P66-CLOSE §§2–3; TeX L.2779–2793): derive the positive outgoing
transfer from the actual source integral and its actual inverse. The
full H1–H13 predecessor is retained, with its ambient frozen derivatives.
The Jacobian, endpoint images, inverse identities and every restriction
of a closed-interval derivative are proved here. All constants precede
the cone and epsilon. CE≥1 is derived from H10. The remaining predecessor is P51E3-lambda0 on the
standing matched background; no P66-JAC supplier is assumed. -/
theorem exteriorRegionEpsilonProposition_coneDataHypotheses_from_source_integral
    : ∀ {CE κ q α : ℝ}, 0 < CE → 0 < κ → 0 ≤ q → q ≤ 1 → 0 < 2-α →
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
  intro CE κ q α hCE hκ hq hq1 hα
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
  obtain ⟨U₀,hU₀,hSmall⟩ := finite_power_threshold (fun _ : Unit => CE)
    (fun _ => 2-α) (fun _ => κ/4) (fun _ => hα) (fun _ => by positivity)
  intro a V₀ ε₀ Λ ha hV₀ hε₀ D Ω r φ lo hBackground hExt hSlope hlo hMap hRows
  have hCE1 : 1 ≤ CE := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hΩL,hΩU,_⟩ :=
      hRows (a,0) ⟨⟨le_rfl,ha⟩,⟨le_rfl,hV₀.le⟩⟩
    have hp : 0 < |a|^q := Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) q
    have hh : CE⁻¹ ≤ CE := (mul_le_mul_iff_left₀ hp).mp (hΩL.trans hΩU)
    by_contra hc
    have hlt : CE < 1 := lt_of_not_ge hc
    have hInv : 1 ≤ CE⁻¹ := (one_le_inv₀ hCE).mpr hlt.le
    exact (not_lt_of_ge (hInv.trans hh)) hlt
  obtain ⟨δJ,hδJ,hJac⟩ := p66Jac_from_full_background_contract
    hCE1 hκ hq hq1 hα ha hV₀ hε₀ hBackground hSlope hlo hMap hRows
  obtain ⟨δ₀,hδ₀,hCut⟩ := cutoff_uniform_threshold
    (lt_min hU₀.1 (abs_pos.mpr ha.ne)) hε₀
  refine ⟨min δJ δ₀,lt_min hδJ hδ₀.1,?_⟩
  intro ε hε
  have heJ : ε ∈ Ioo 0 δJ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have he₀ : ε ∈ Ioo 0 δ₀ := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨he,he1,hcut⟩ := hCut ε he₀
  let b := Elem.uEps ε
  let S := Icc (lo ε) V₀
  let γ := fun v => Gt36.bondiGamma D Ω r (b,v)
  let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
  let W := F V₀
  let V := Function.invFunOn F S
  have hb : b < 0 := Elem.uEps_neg he.1
  have hbabs : 0 < |b| := abs_pos.mpr hb.ne
  have hbase : 0 < 2*|b|^q := mul_pos (by norm_num) (Real.rpow_pos_of_pos hbabs _)
  have hab : a < b := by
    have hh : |b| < |a| := hcut.trans_le (min_le_right _ _)
    rw [abs_of_neg ha,abs_of_neg hb] at hh
    linarith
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
    obtain ⟨_,_,_,_,hf,_,_,_,_,hr,_,_,_,_,hωr,_⟩ := hRows (b,v) ⟨hbD,hv⟩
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
      obtain ⟨_,_,_,_,_,_,_,_,hErr,_⟩ := hRows (b,v) ⟨hbD,hv⟩
      have hs := hSmall |b| ⟨abs_nonneg _,(hcut.trans_le (min_le_left _ _)).le⟩ ()
      have hs' := mul_le_mul_of_nonneg_right hs
        (Real.rpow_nonneg (abs_nonneg b) (q+2))
      have hl := (abs_le.mp hErr).1
      have hPow : |b|^((q+1)+1) = |b|^(q+2) := by congr 1; ring
      rw [hPow]
      nlinarith [hs']
  obtain ⟨hF,hV,hWidth,hMapV,hJ⟩ := hJac ε heJ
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

/-- Graph node P:exterior-region-epsilon-proposition#tilde-v-extension-bounds
(TeX L.2779–2782): the three printed inverse-coordinate derivative
bounds for the actual source integral, uniformly in epsilon, from the
full background predecessor. Its C is chosen before the cone and data.
The normalization CE≥1 is derived from H10; it is not an extra hypothesis.
No reduced P51E3 premise or assumed P66-JAC equation is used. -/
theorem exteriorRegionEpsilonProposition_tildeVExtensionBounds_from_source_integral
    : ∀ {CE κ q α : ℝ}, 0 < CE → 0 < κ → 0 ≤ q → q ≤ 1 → 0 < 2-α →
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
  have hCE1 : 1 ≤ CE := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hΩL,hΩU,_⟩ :=
      hRows (a,0) ⟨⟨le_rfl,ha⟩,⟨le_rfl,hV₀.le⟩⟩
    have hp : 0 < |a|^q := Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) q
    have hh : CE⁻¹ ≤ CE := (mul_le_mul_iff_left₀ hp).mp (hΩL.trans hΩU)
    by_contra hc
    have hlt : CE < 1 := lt_of_not_ge hc
    have hInv : 1 ≤ CE⁻¹ := (one_le_inv₀ hCE).mpr hlt.le
    exact (not_lt_of_ge (hInv.trans hh)) hlt
  obtain ⟨δ,hδ,hJac⟩ := p66Jac_from_full_background_contract
    hCE1 hκ hq hq1 hα ha hV₀ hε₀ hBackground hSlope hlo hMap hRows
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
