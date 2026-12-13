module

public import CriticalCollapse.Proofs.P66ExtB.ConeData
public import CriticalCollapse.Proofs.P66ExtB.Corner
public import CriticalCollapse.Proofs.P66ExtB.UniformSmallness
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph nodes P66-TRANS and
P:exterior-region-epsilon-proposition#cone-data-hypotheses
(P51-E3-ROWS §1.3; P66-CLOSE §3; TeX L.2789–2793): the full outgoing
transfer uniformly in the actual cutoff epsilon, with all H1–H13 of
P51E3-lambda0 retained on the whole background exterior and all
J0/J2/J3/J4/W clauses retained, including the forward coordinate and inverse identities. Restriction to every later cone is
pointwise in the same background. Positive radial slope is derived from
H7 after one uniform cutoff shrink. C_L precedes the cone, widths,
background fields and epsilon. Only pure outgoing rows enter the result,
as specified in P66-BOOTSTRAP §1.2 and §3.2. -/
theorem p66Trans_of_inputs
    : ∀ {CE κ q α : ℝ}, 0 ≤ CE → 0 < κ → 0 < 2-α →
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    let K := 38*κJ^3*A^4
    ∃ U ∈ Ioc (0 : ℝ) 1,
    ∀ (a V₀ ε₀ Λ : ℝ), a < 0 → |a| ≤ U → 0 < V₀ → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (lo W : ℝ → ℝ) (V F : ℝ → ℝ → ℝ) (oldLo : ℝ → ℝ),
    let D := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ ε ∈ Ioo 0 ε₀, lo ε ≤ 0) →
    ∀ (_hP51E3Lambda0 : ∀ p ∈ D,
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
          CE*|p.1|^((j : ℝ)*(q+1)-1)))
    (_hP66Jac : ∀ ε ∈ Ioo 0 ε₀,
      F ε 0 = 0 ∧ W ε = F ε V₀ ∧ lo ε = F ε (oldLo ε) ∧
      ContDiffOn ℝ 4 (F ε) (Icc (oldLo ε) V₀) ∧
      LeftInvOn (V ε) (F ε) (Icc (oldLo ε) V₀) ∧
      RightInvOn (V ε) (F ε) (Icc (lo ε) (W ε)) ∧
      let b := Elem.uEps ε
      let S := Icc (lo ε) (W ε)
      let l := fun v => Real.log (Gt36.bondiGamma D Ω r (b,v))
      (∀ w ∈ Icc 0 (W ε),
        let J := derivWithin (V ε) S w
        κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ J ∧ J ≤ κJ ∧
        iteratedDerivWithin 2 (V ε) S w =
          ε*(2-ε)*J^2*derivWithin l (Icc 0 V₀) (V ε w) ∧
        |iteratedDerivWithin 2 (V ε) S w| ≤ 4*ε*κJ^2*A^2*|b|^(q+1) ∧
        iteratedDerivWithin 3 (V ε) S w = ε*(2-ε)*J^3*
          (2*(ε*(2-ε))*(derivWithin l (Icc 0 V₀) (V ε w))^2+
            iteratedDerivWithin 2 l (Icc 0 V₀) (V ε w)) ∧
        |iteratedDerivWithin 3 (V ε) S w| ≤ 22*ε*κJ^3*A^4*|b|^(2*(q+1))) ∧
      ContDiffOn ℝ 4 (V ε) S ∧
      κJ⁻¹*V₀ ≤ W ε ∧ W ε ≤ κJ*V₀ ∧
      MapsTo (V ε) (Icc 0 (W ε)) (Icc 0 V₀)),
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
    let b := Elem.uEps ε
    let W := W ε
    let V := V ε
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
  intro CE κ q α hCE hκ hα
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
  obtain ⟨U,hU,hSmall⟩ := finite_power_threshold (fun _ : Unit => CE)
    (fun _ => 2-α) (fun _ => κ/4) (fun _ => hα) (fun _ => by positivity)
  refine ⟨U,hU,?_⟩
  intro a V₀ ε₀ Λ ha haU hV₀ hε₀ Ω r φ lo W V F oldLo hBackground hlo hRows hJacFull
  have hJac := fun ε hε => (hJacFull ε hε).2.2.2.2.2.2
  let D := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
  have hD : UniqueDiffOn ℝ D := hBackground.2.1
  have hT : UniqueDiffOn ℝ (Icc (0 : ℝ) V₀) := uniqueDiffOn_Icc hV₀
  obtain ⟨δ,hδ,hCut⟩ := cutoff_uniform_threshold (abs_pos.mpr ha.ne) hε₀
  refine ⟨δ,hδ.1,?_⟩
  intro ε hε
  obtain ⟨he,he1,hcut⟩ := hCut ε hε
  let b := Elem.uEps ε
  have hb : b < 0 := Elem.uEps_neg he.1
  have hab : a < b := by
    change |b| < |a| at hcut
    rw [abs_of_neg ha,abs_of_neg hb] at hcut
    linarith
  have hbD : b ∈ Ico a (0 : ℝ) := ⟨hab.le,hb⟩
  let Q := Icc a b ×ˢ Icc (0 : ℝ) V₀
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod hT
  have hQD : Q ⊆ D := fun p hp => ⟨⟨hp.1.1,hp.1.2.trans_lt hb⟩,hp.2⟩
  have hSol := Model2.isDoubleNullSolution_mono hBackground hQD hQ
  have hSlopeD (p : ℝ × ℝ) (hp : p ∈ Q) :
      κ/4*|p.1|^(q+2) ≤ partialV D r p := by
    obtain ⟨_,_,_,_,_,_,_,_,hSlope,_⟩ := hRows p (hQD hp)
    have hp0 : p.1 < 0 := hp.1.2.trans_lt hb
    have hx : |p.1| ≤ U := by
      rw [abs_of_neg hp0]
      have hau : -p.1 ≤ |a| := by rw [abs_of_neg ha]; linarith [hp.1.1]
      exact hau.trans haU
    have hs := hSmall |p.1| ⟨abs_nonneg _,hx⟩ ()
    have hs' := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (abs_nonneg p.1) (q+2))
    have hl := (abs_le.mp hSlope).1
    nlinarith [hs']
  have hRPartial (p : ℝ × ℝ) (hp : p ∈ Q) : partialV Q r p = partialV D r p :=
    Model2.partialV_subset hQD hQ hp
      (hBackground.2.2.2.1.differentiableOn (by norm_num) p (hQD hp))
  have hPos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < partialV Q r p := by
    rw [hRPartial p hp]
    exact (mul_pos (by positivity) (Real.rpow_pos_of_pos
      (abs_pos.mpr (hp.1.2.trans_lt hb).ne) _)).trans_le (hSlopeD p hp)
  have jet {j k : ℕ} {f : ℝ × ℝ → ℝ} (hj : j ≤ k)
      (hf : ContDiffOn ℝ k f D) (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      iteratedDerivWithin j (fun v => f (b,v)) (Icc 0 V₀) v =
        ((partialV D)^[j] f) (b,v) :=
    (GGGou2.iterate_partialV_edge hT hD hbD j
      (hf.of_le (by exact_mod_cast hj)) v hv).symm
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
      convert hSlopeD (b,v) ⟨right_mem_Icc.mpr hab.le,hv⟩ using 1
      congr 2
      ring
  obtain ⟨hJ,hV,hWl,hWu,hMap⟩ := hJac ε he
  have hW : 0 < W ε := (mul_pos (by positivity : 0 < κJ⁻¹) hV₀).trans_le hWl
  have hS : UniqueDiffOn ℝ (Icc (lo ε) (W ε)) :=
    uniqueDiffOn_Icc ((hlo ε he).trans_lt hW)
  have hP : UniqueDiffOn ℝ (Icc (0 : ℝ) (W ε)) := uniqueDiffOn_Icc hW
  have hjets (j : ℕ) (hj : j ≤ 4) (w : ℝ) (hw : w ∈ Icc 0 (W ε)) :
      iteratedDerivWithin j (V ε) (Icc 0 (W ε)) w =
        iteratedDerivWithin j (V ε) (Icc (lo ε) (W ε)) w :=
    intervalJets_subset (Icc_subset_Icc (hlo ε he) le_rfl) hP hS
      (hV.of_le (by exact_mod_cast hj)) hw
  have hGamma : EqOn
      (fun v => Real.log (Gt36.bondiGamma Q Ω r (b,v)))
      (fun v => Real.log (Gt36.bondiGamma D Ω r (b,v))) (Icc 0 V₀) := by
    intro v hv
    simp only [Gt36.bondiGamma,hRPartial (b,v) ⟨right_mem_Icc.mpr hab.le,hv⟩]
  have hLocalJac : ContDiffOn ℝ 4 (V ε) (Icc 0 (W ε)) ∧
      MapsTo (V ε) (Icc 0 (W ε)) (Icc 0 V₀) ∧
      ∀ w ∈ Icc 0 (W ε),
        K⁻¹ ≤ derivWithin (V ε) (Icc 0 (W ε)) w ∧
        derivWithin (V ε) (Icc 0 (W ε)) w ≤ K ∧
        |iteratedDerivWithin 2 (V ε) (Icc 0 (W ε)) w| ≤ K*|b|^(q+1) ∧
        |iteratedDerivWithin 3 (V ε) (Icc 0 (W ε)) w| ≤ K*|b|^(2*(q+1)) ∧
        iteratedDerivWithin 2 (V ε) (Icc 0 (W ε)) w =
          ε*(2-ε)*(derivWithin (V ε) (Icc 0 (W ε)) w)^2 *
            derivWithin (fun v => Real.log (Gt36.bondiGamma Q Ω r (b,v)))
              (Icc 0 V₀) (V ε w) := by
    refine ⟨hV.mono (Icc_subset_Icc (hlo ε he) le_rfl),hMap,?_⟩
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
        _ ≤ K*|b|^(q+1) := by nlinarith [Real.rpow_nonneg (abs_nonneg b) (q+1)]
    · calc
        _ ≤ 22*ε*κJ^3*A^4*|b|^(2*(q+1)) := hb₃
        _ ≤ 22*1*κJ^3*A^4*|b|^(2*(q+1)) := by gcongr
        _ ≤ K*|b|^(2*(q+1)) := by nlinarith [Real.rpow_nonneg (abs_nonneg b) (2*(q+1))]
    · rw [derivWithin_congr hGamma (hGamma (hMap hw))]
      exact hid₂
  exact exteriorRegionEpsilonProposition_coneDataHypotheses_of_inputs hab hb hV₀ hW
    hCE hK he.1.le he1 hSol hPos hLocalRows hLocalJac

end CriticalCollapse.P66ExtB
