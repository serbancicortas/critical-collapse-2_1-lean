module

public import CriticalCollapse.Proofs.MiscBGB.ActualRegionI
public import CriticalCollapse.Proofs.MiscBGB.PhysicalSolution
public import CriticalCollapse.Proofs.Gcc258.Agreement
public import CriticalCollapse.Proofs.LocRi191.RegionPast
public import CriticalCollapse.Proofs.Prio7.RegionIPositivity
public import CriticalCollapse.Proofs.RrChainB.FCompactProfile

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem NCData Ri211 Riabc272 RrChainA RrChainB MiscBGB Gt36
open scoped Function

theorem regionI_same_background {c K Λ u : ℝ} (hK : 0 < K) (hΛ : Λ < 0)
    {O r f O' r' f' : ℝ × ℝ → ℝ} :
    let D := regionK (c^2) K u
    IsDoubleNullSolution 3 Λ D O r f → IsDoubleNullSolution 3 Λ D O' r' f' →
    HasCenterData D (phiCenterLog c) O r f →
    HasCenterData D (phiCenterLog c) O' r' f' →
    EqOn r r' D ∧ EqOn f f' D := by
  intro D hs hs' hc hc'
  have pos {W R P : ℝ × ℝ → ℝ} (h : HasCenterData D (phiCenterLog c) W R P)
      (q : ℝ × ℝ) (hq : q ∈ D) (hq' : q.1 < q.2) : 0 < R q :=
    lt_of_le_of_ne (h.1 q hq).1 (fun he => hq'.ne ((h.1 q hq).2.mp he.symm))
  have diag {W R P : ℝ × ℝ → ℝ} (h : HasCenterData D (phiCenterLog c) W R P)
      (t : ℝ) (ht : (t,t) ∈ D) :
      R (t,t) = 0 ∧ partialV D R (t,t) = 1/2 ∧ W (t,t) = 1 ∧
        P (t,t) = phiCenterLog c t :=
    ⟨(h.1 (t,t) ht).2.mpr rfl, (h.2 (t,t) ht rfl).1,
      (h.2 (t,t) ht rfl).2.2.2.2.1, (h.2 (t,t) ht rfl).2.1⟩
  have agree (p : ℝ × ℝ) (hp : p ∈ D) := by
    have hT := riaEs_region_triangle (sq_nonneg c) hK hp
    exact Gcc258.gtContC_compareAt hΛ hs hs' hp.2.2.1 hT hT (pos hc) (pos hc')
      (fun t ht => diag hc t (hT ⟨ht.1,le_rfl,ht.2⟩))
      (fun t ht => diag hc' t (hT ⟨ht.1,le_rfl,ht.2⟩))
  exact ⟨fun p hp => (agree p hp).2.1,fun p hp => (agree p hp).2.2⟩

/-- The fixed background incoming profile on the original Region I image. -/
theorem regionI_reference_profile {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ u ∈ Ico (-U) (0 : ℝ),
      let c := b0c n
      let K := curveCoeffEps c Λ 0
      let b := vCurveEps c Λ 0 u
      let D := regionK (c^2) K u
      let r := bgSourceRadius hn hΛ u
      let f := bgSourceScalar hn hΛ u
      let O := bgSourceLapse hn hΛ u
      let chart := bondiMap r
      let F := f ∘ Function.invFunOn chart D
      let R := r (u,b)
      u < b ∧ b < 0 ∧ IsDoubleNullSolution 3 Λ D O r f ∧
      HasCenterData D (phiCenterLog c) O r f ∧
      InjOn chart D ∧ (∀ p ∈ D, 0 ≤ r p ∧ r p ≤ |p.1|) ∧
      0 < R ∧
      (∀ v ∈ Icc u b, r (u,v) ∈ Icc 0 R ∧ (b-v)/2 ≤ R-r (u,v)) ∧
      (∀ ρ, (u,ρ) ∈ chart '' D ↔ ρ ∈ Icc 0 R) ∧
      F (u,0) = phiCenterLog c u ∧
      ContDiffOn ℝ 3 (fun ρ => F (u,ρ)) (Icc 0 R) ∧
      (∀ j ≤ 3, ∀ ρ ∈ Icc 0 R,
        iteratedDerivWithin j (fun x => F (u,x)) (Icc 0 R) ρ =
          ((partialV (chart '' D))^[j] F) (u,ρ)) ∧
      ∃ M ≥ 0, ∀ j ≤ 3, ∀ ρ ∈ Icc 0 R,
        |iteratedDerivWithin j (fun x => F (u,x)) (Icc 0 R) ρ| ≤ M := by
  let c := b0c n
  let K := curveCoeffEps c Λ 0
  have hc : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hc0 : cEps c 0 ≠ 0 := by simpa [cEps] using hc
  have curve (t : ℝ) : vCurveEps c Λ 0 t = -(K*|t|^(c^2+2)) := by
    simpa [K,cEps] using (rrP_curveFormula (Λ := Λ) hc0 t)
  obtain ⟨_,_,U0,hU0,hU01,hU0S,H⟩ := bgSource_regionI_bounds hn hΛ
  let U := min U0 (1/(1+K))
  refine ⟨U,lt_min hU0 (by positivity),?_⟩
  intro u hu _ _ b D r f O chart F R
  have huU : |u| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hu0 := huU.trans (min_le_left U0 (1/(1+K)))
  have hu1 := hu0.trans hU01
  have huS : u ∈ Ico (-(bgSourceCutoff hn hΛ)) 0 := by
    refine ⟨?_,hu.2⟩
    have hb := hu0.trans hU0S
    rw [abs_of_neg hu.2] at hb
    linarith
  have huK : K*|u|^(c^2+1) < 1 := by
    have hp : |u|^(c^2+1) ≤ |u| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (abs_pos.mpr hu.2.ne) hu1 (show (1:ℝ) ≤ c^2+1 by linarith only [sq_nonneg c])
    have hh : K*(1/(1+K)) < 1 := by
      rw [mul_one_div,div_lt_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left (hp.trans (huU.trans (min_le_right _ _))) hK.le).trans_lt hh
  have hb : u < b := by
    change u < vCurveEps c Λ 0 u
    rw [curve,show c^2+2 = (c^2+1)+1 by ring,Real.rpow_add (abs_pos.mpr hu.2.ne),
      Real.rpow_one]
    have hh := mul_lt_mul_of_pos_right huK (abs_pos.mpr hu.2.ne)
    rw [abs_of_neg hu.2] at hh ⊢
    linarith only [hh]
  have hbn : b < 0 := vCurveEps_neg c Λ 0 u hΛ hc0 hu.2
  have hD : UniqueDiffOn ℝ D := riaBc_region_uniqueDiff (sq_nonneg c) hK hu.2 huK
  have hCoeff : (4:ℝ)^(zC c-1)*|Λ|^(1/c^2) = K/4 := by
    rw [Real.rpow_sub_one (by norm_num : (4:ℝ) ≠ 0)]
    simp only [K,curveCoeffEps,zEps,cEps,sub_zero,one_mul,zC,Real.rpow_eq_pow]
    ring
  let L := regionK (c^2) (K/4) u
  have hDL : D ⊆ L := by
    intro p hp
    refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_right (show K/4 ≤ K by linarith)
      (Real.rpow_nonneg (abs_nonneg p.1) (c^2+2))
    exact neg_le_neg hh
  have hLD : L ⊆ b0D u := by
    intro p hp
    refine ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos ?_)⟩
    exact mul_pos (div_pos hK (by norm_num)) (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
  have hsub := hDL.trans hLD
  obtain ⟨hs,hd,_,_,_⟩ := bgSource_solution hn hΛ u huS
  have hsD := Model2.isDoubleNullSolution_mono (hs 3 (by decide)) hsub hD
  have hdD := LocRi191.hasCenterData_restrict (hs 2 le_rfl) hd hsub hD
  have hlo := Prio7.rr63B_backgroundOutgoingLower hK hΛ.le hsD hdD
  have hv : ∀ p ∈ D, 0 < partialV D r p := fun p hp => (by norm_num : (0:ℝ) < 1/2).trans_le (hlo p hp)
  have hrad : ∀ p ∈ D, 0 ≤ r p ∧ r p ≤ |p.1| := by
    intro p hp
    have hmem := hDL hp
    have hrows := H u hu.2 hu0
    dsimp only at hrows
    change ∀ p ∈ regionK (c^2) ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) u, _ at hrows
    rw [hCoeff] at hrows
    refine ⟨(hdD.1 p hp).1,?_⟩
    have hr := (hrows p hmem).2.2.2.2.2.1
    have hneg := (hsub hp).2.2
    rw [abs_of_neg hp.2.1]
    linarith only [hr,hneg,hp.2.1]
  have hseg : ∀ v ∈ Icc u b, (u,v) ∈ D := by
    intro v hv'
    exact ⟨le_rfl,hu.2,hv'.1,hv'.2.trans_eq (curve u)⟩
  have hz : r (u,u) = 0 := (hdD.1 _ (hseg u ⟨le_rfl,hb.le⟩)).2.mpr rfl
  have hR1 : ContDiffOn ℝ 1 r D := hsD.2.2.2.1.of_le (by norm_num)
  obtain ⟨hm,him⟩ := rr63F_sourceRadialImage hR1 hseg (fun v hv' => hv _ (hseg v hv'))
  have hI : (fun v => r (u,v)) '' Icc u b = Icc 0 R := by rw [him hb.le,hz]
  have hR : 0 < R := by
    simpa only [hz] using hm ⟨le_rfl,hb.le⟩ ⟨hb.le,le_rfl⟩ hb
  obtain ⟨hinj,hinv⟩ := rr63Dc2Cons_backgroundInverseC3 (show 0 ≤ c^2+2 by positivity) hK
    hD (hsD.2.2.2.1.of_le (by norm_num)) hv
  have htrace : MonotoneOn (fun v => r (u,v)-v/2) (Icc u b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u b)
      ((hR1.continuousOn.comp (by fun_prop) hseg).sub (by fun_prop))
      (f' := fun v => partialV D r (u,v)-1/2)
    · intro v hv'
      have h := rr63Dc2I2_verticalDerivative (hR1.differentiableOn (by norm_num) _ (hseg _ (interior_subset hv')))
        (fun w hw => hseg w (interior_subset hw))
      simpa only [Pi.sub_def,Function.comp_def,id,div_eq_mul_inv,one_mul] using h.sub (((hasDerivAt_id v).mul_const ((2:ℝ)⁻¹)).hasDerivWithinAt)
    · intro v hv'
      exact sub_nonneg.mpr (hlo _ (hseg _ (interior_subset hv')))
  have hmem : ∀ ρ, (u,ρ) ∈ chart '' D ↔ ρ ∈ Icc 0 R := by
    intro ρ
    rw [← hI]
    constructor
    · rintro ⟨⟨w,v⟩,hp,he⟩
      have hw : w = u := congrArg Prod.fst he
      subst w
      exact ⟨v,⟨hp.2.2.1,hp.2.2.2.trans_eq (curve u).symm⟩,congrArg Prod.snd he⟩
    · rintro ⟨v,hv',rfl⟩
      exact mem_image_of_mem chart (hseg v hv')
  have hf0 : F (u,0) = phiCenterLog c u := by
    have h0 := hseg u ⟨le_rfl,hb.le⟩
    have he : chart (u,u) = (u,0) := Prod.ext rfl hz
    rw [← he]
    exact (congrArg f (hinj.leftInvOn_invFunOn h0)).trans (hdD.2 _ h0 rfl).2.1
  refine ⟨hb,hbn,hsD,hdD,hinj,hrad,hR,?_,hmem,hf0,?_⟩
  · intro v hv'
    refine ⟨hI ▸ mem_image_of_mem (fun w => r (u,w)) hv', ?_⟩
    linarith only [htrace hv' ⟨hb.le,le_rfl⟩ hv'.2]
  simpa only [R,chart,F,f,hz,Function.comp_def] using
    rr63F_compactRadialProfile hb hD hR1 hsD.2.2.2.2.1 hv hinv hseg

end CriticalCollapse.Cond
