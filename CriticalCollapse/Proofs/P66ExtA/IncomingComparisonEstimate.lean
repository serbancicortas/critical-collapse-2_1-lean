module

public import CriticalCollapse.Proofs.P66ExtA.ExteriorAssembly
public import CriticalCollapse.Proofs.P66ExtB.RadialChart
public import CriticalCollapse.Proofs.BnChainE.EqualRadius
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

set_option autoImplicit false

/-- BNASM-CINEXT. The two characteristic segments connect the exterior
incoming cone to the outgoing corner, where the scaled scalar data coincide. -/
theorem exteriorScalar_sameLabel_of_corner
    {a b W T ε C q β : ℝ} {D : Set (ℝ × ℝ)} {φ φE : ℝ × ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hT : 0 < T) (hTW : T ≤ W)
    (hβ : 0 < β) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hSub : exteriorRectangle a b T ⊆ D)
    (hφ : DifferentiableOn ℝ φ D)
    (hφE : DifferentiableOn ℝ φE (exteriorRectangle a b W))
    (hTop : φE (b,0) = (1-ε)*φ (b,0))
    (hU : ∀ u ∈ Icc a b,
      |partialU (exteriorRectangle a b W) φE (u,0)-(1-ε)*partialU D φ (u,0)| ≤
        C*ε*|u|^(β-1))
    (hV : ∀ v ∈ Icc 0 T,
      |partialV (exteriorRectangle a b W) φE (a,v)-(1-ε)*partialV D φ (a,v)| ≤
        C*ε*|a|^q) :
    ∀ v ∈ Icc 0 T, |φE (a,v)-(1-ε)*φ (a,v)| ≤
      ((C/β)*|a|^β + C*|a|^q*T)*ε := by
  let f := fun u => φE (u,0)-(1-ε)*φ (u,0)
  let df := fun u => partialU (exteriorRectangle a b W) φE (u,0)-(1-ε)*partialU D φ (u,0)
  have hf (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt f (df u) (Icc a b) u := by
    have hm : MapsTo (fun t : ℝ => (t,0)) (Icc a b) D :=
      fun _ ht => hSub ⟨ht,le_rfl,hT.le⟩
    have h := ((hφ _ (hm hu)).hasFDerivWithinAt).comp_hasDerivWithinAt u
      ((hasDerivWithinAt_id u _).prodMk (hasDerivWithinAt_const u _ (0:ℝ))) hm
    exact (Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0:ℝ) ∈ Icc 0 W from ⟨le_rfl,hT.le.trans hTW⟩)
      (hφE _ ⟨hu,le_rfl,hT.le.trans hTW⟩)).sub (h.const_mul _)
  let g := fun u : ℝ => -(C*ε/β)*(-u)^β
  have hg (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt g (C*ε*|u|^(β-1)) (Icc a b) u := by
    have hu' := hu.2.trans_lt hb
    have hd := (((hasDerivAt_id u).neg.rpow_const
      (p := β) (Or.inl (neg_ne_zero.mpr hu'.ne))).const_mul (-(C*ε/β))).hasDerivWithinAt
      (s := Icc a b)
    convert hd using 1
    · rfl
    · simp only [abs_of_neg hu', Pi.neg_apply, id_eq]
      field_simp [hβ.ne']
  have monotone (F dF : ℝ → ℝ)
      (hd : ∀ u ∈ Icc a b, HasDerivWithinAt F (dF u) (Icc a b) u)
      (hp : ∀ u ∈ Icc a b, 0 ≤ dF u) : MonotoneOn F (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
      (fun u hu => hp u (interior_subset hu))
  have hPlus := monotone (g+f) _ (fun u hu => (hg u hu).add (hf u hu))
    (fun u hu => by linarith [(abs_le.mp (hU u hu)).1])
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hMinus := monotone (g-f) _ (fun u hu => (hg u hu).sub (hf u hu))
    (fun u hu => by linarith [(abs_le.mp (hU u hu)).2])
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hfb : f b = 0 := sub_eq_zero.mpr hTop
  simp only [Pi.add_apply,Pi.sub_apply,hfb,add_zero,sub_zero] at hPlus hMinus
  have hgb : g b ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (Real.rpow_nonneg (neg_nonneg.mpr hb.le) _)
  have hfa : |f a| ≤ ((C/β)*|a|^β)*ε := by
    have he : g a = -(((C/β)*|a|^β)*ε) := by
      rw [abs_of_neg (hab.trans hb)]
      dsimp only [g]
      ring
    rw [he] at hPlus hMinus
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let s := fun v => φE (a,v)-(1-ε)*φ (a,v)
  have hs (v : ℝ) (hv : v ∈ Icc 0 T) :
      HasDerivWithinAt s (partialV (exteriorRectangle a b W) φE (a,v)-
        (1-ε)*partialV D φ (a,v)) (Icc 0 T) v := by
    have hm : MapsTo (fun w : ℝ => (a,w)) (Icc 0 T) D :=
      fun _ hw => hSub ⟨⟨le_rfl,hab.le⟩,hw⟩
    have h := ((hφ _ (hm hv)).hasFDerivWithinAt).comp_hasDerivWithinAt v
      ((hasDerivWithinAt_const v _ a).prodMk (hasDerivWithinAt_id v _)) hm
    exact ((Calc.hasDerivWithinAt_slice_partialV (p := (a,v))
      (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)
      (hφE _ ⟨⟨le_rfl,hab.le⟩,hv.1,hv.2.trans hTW⟩)).mono
        (Icc_subset_Icc le_rfl hTW)).sub (h.const_mul _)
  intro v hv
  have hΔ := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hs
    (fun w hw => by simpa only [Real.norm_eq_abs] using hV w hw)
    (left_mem_Icc.mpr hT.le) hv
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hv.1] at hΔ
  change |s v| ≤ _
  have hs0 : s 0 = f a := rfl
  calc
    |s v| ≤ |s v-s 0|+|s 0| := by simpa only [sub_add_cancel] using abs_add_le (s v-s 0) (s 0)
    _ ≤ (C*ε*|a|^q)*T+((C/β)*|a|^β)*ε :=
      add_le_add (hΔ.trans (mul_le_mul_of_nonneg_left hv.2 (by positivity)))
        (hs0.symm ▸ hfa)
    _ = _ := by ring

/-- BNASM-CINEXT. A positive terminal radius slope propagates to the
whole closed incoming slice by the outgoing Raychaudhuri equation. -/
theorem exteriorIncomingSlope_of_terminal
    {Λ a l top : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ht : l ≤ top) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hm : MapsTo (fun v => (a,v)) (Icc l top) D)
    (hr : ∀ v ∈ Icc l top, 0 ≤ r (a,v))
    (hTop : 0 < partialV D r (a,top)) :
    ∀ v ∈ Icc l top, 0 < partialV D r (a,v) := by
  let ray := fun p => (Ω p)⁻¹ * partialV D r p
  have hΩ := hs.2.2.2.2.2.1
  have hRay : ContDiffOn ℝ 1 ray D :=
    ((hs.2.2.1.of_le (by norm_num)).inv (fun p hp => (hΩ p hp).ne')).mul
      (DoubleNull.contDiffOn_partialV (n := 1) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1)
  intro v hv
  have hSeg (w : ℝ) (hw : w ∈ Icc v top) : (a,w) ∈ D :=
    hm (show w ∈ Icc l top from ⟨hv.1.trans hw.1,hw.2⟩)
  have hInt := Energy2.integral_partialV_segment (a := v) (b := top) (u := a)
    hs.2.1 hRay (by simpa only [uIcc_of_le hv.2] using hSeg)
  have hSign : (∫ w in v..top, partialV D ray (a,w)) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hv.2
    intro w hw
    have hEq := (hs.2.2.2.2.2.2 (a,w) (hSeg w hw)).2.2.2.2
    change 0 ≤ -partialV D (fun p => (Ω p)⁻¹ * partialV D r p) (a,w)
    rw [hEq,neg_neg]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hΩ _ (hSeg w hw)).le)
      (hr w ⟨hv.1.trans hw.1,hw.2⟩)) (sq_nonneg _)
  rw [hInt] at hSign
  have hp : 0 < ray (a,top) := mul_pos (inv_pos.mpr (hΩ _ (hm ⟨ht,le_rfl⟩))) hTop
  exact pos_of_mul_pos_right (hp.trans_le (sub_nonpos.mp hSign))
    (inv_nonneg.mpr (hΩ _ (hm hv)).le)

/-- BNASM-CINEXT. A fixed incoming slice with positive radius slope has
a C3 scalar profile on its closed radial image. -/
theorem exteriorIncomingScalar_radialProfile
    {Λ a l W : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hlW : l < W) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSlice : BondiConv2.fixedUSlice D a = Icc l W)
    (hPos : ∀ v ∈ Icc l W, 0 < partialV D r (a,v)) :
    let R := fun v => r (a,v)
    let I := Icc l W
    let f := fun ρ => φ (a,Function.invFunOn R I ρ)
    R l < R W ∧ R '' I = Icc (R l) (R W) ∧
    ContDiffOn ℝ 3 f (Icc (R l) (R W)) ∧ EqOn (f ∘ R) (fun v => φ (a,v)) I := by
  intro R I f
  have hm : MapsTo (fun v => (a,v)) I D := fun v hv =>
    show v ∈ BondiConv2.fixedUSlice D a from hSlice.symm ▸ hv
  have hR := hs.2.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn hm
  have hφ := hs.2.2.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn hm
  have hP (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
    have h := BondiConv2.derivWithin_fixedUSlice_eq_partialV (D := D) (p := (a,v))
      (by change UniqueDiffWithinAt ℝ (BondiConv2.fixedUSlice D a) v
          rw [hSlice]
          exact uniqueDiffOn_Icc hlW v hv)
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hm hv))
    rw [hSlice] at h
    exact h.symm ▸ hPos v hv
  obtain ⟨hlt,hImg,hV,hLeft,_,hInv⟩ := P66ExtB.radialChart_interval hlW hR hP
  exact ⟨hlt,hImg,hφ.comp (hInv.of_le (by norm_num)) hV,
    fun v hv => congrArg (fun w => φ (a,w)) (hLeft hv)⟩

/-- BNASM-CINEXT. For a fixed background C3 radial profile, same-label
bounds of order zero through two and a radius displacement bound give
the equal-radius estimates at all three orders. -/
theorem exteriorIncoming_equalRadius
    {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    ∃ M > 0, ∀ {J Iε : Set ℝ} {R RE fE : ℝ → ℝ} {A B ε : ℝ},
      0 ≤ ε → ε ≤ 1 →
      (∀ v ∈ J, |RE v-R v| ≤ B*ε) →
      (∀ v ∈ J, R v ∈ Icc a b ∧ RE v ∈ Icc a b) →
      (∀ v ∈ J, ∀ j : ℕ, j ≤ 2 →
        |iteratedDerivWithin j fE Iε (RE v)-(1-ε)*iteratedDerivWithin j f (Icc a b) (R v)| ≤ A*ε) →
      ∀ v ∈ J, ∀ j : ℕ, j ≤ 2 →
        |iteratedDerivWithin j fE Iε (RE v)-iteratedDerivWithin j f (Icc a b) (RE v)| ≤
          (A+M*B+M)*ε := by
  have hI := uniqueDiffOn_Icc hab
  have bounds (j : Fin 4) : ∃ M : ℝ, ∀ ρ ∈ Icc a b,
      |iteratedDerivWithin j.val f (Icc a b) ρ| ≤ M := by
    have hj : (j.val : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    obtain ⟨m,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn_iteratedDerivWithin hj hI)
    exact ⟨m,fun ρ hρ => by simpa only [Real.norm_eq_abs] using hm ρ hρ⟩
  choose m hm using bounds
  let M := max 1 (Finset.univ.sup' Finset.univ_nonempty m)
  have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
  have hBound (j : ℕ) (hj : j ≤ 3) (ρ : ℝ) (hρ : ρ ∈ Icc a b) :
      |iteratedDerivWithin j f (Icc a b) ρ| ≤ M :=
    (hm ⟨j,by omega⟩ ρ hρ).trans ((Finset.le_sup' m (Finset.mem_univ ⟨j,by omega⟩)).trans (le_max_right _ _))
  refine ⟨M,hM,?_⟩
  intro J Iε R RE fE A B ε hε hε1 hR hRange hPair v hv j hj
  by_cases hj0 : j = 0
  · subst j
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le
      (hf.differentiableOn (by norm_num))
      (fun ρ hρ => by simpa only [← iteratedDerivWithin_one,Real.norm_eq_abs] using hBound 1 (by omega) ρ hρ)
      (hRange v hv).2 (hRange v hv).1
    simp only [Real.norm_eq_abs] at h
    have hShift : |f (R v)-f (RE v)| ≤ M*(B*ε) :=
      h.trans (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm] using hR v hv) hM.le)
    have hPair' := hPair v hv 0 (by omega)
    simp only [iteratedDerivWithin_zero] at hPair' ⊢
    have hId : fE (RE v)-f (RE v) =
        (fE (RE v)-(1-ε)*f (R v)) + ((1-ε)*(f (R v)-f (RE v)) + (-ε)*f (RE v)) := by ring
    have hScale : |1-ε| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hε1)]; linarith
    have hShift' : |(1-ε)*(f (R v)-f (RE v))| ≤ M*(B*ε) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hScale (abs_nonneg _)).trans (by simpa using hShift)
    have hBg : |(-ε)*f (RE v)| ≤ ε*M := by
      rw [abs_mul, abs_neg, abs_of_nonneg hε]
      apply mul_le_mul_of_nonneg_left _ hε
      simpa only [iteratedDerivWithin_zero] using hBound 0 (by omega) _ (hRange v hv).2
    rw [hId]
    calc
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ A*ε+(M*(B*ε)+ε*M) := add_le_add hPair' (add_le_add hShift' hBg)
      _ = _ := by ring
  · exact BnChainE.bnasmEqr (σ := 1) hab hε hε1 (Or.inr rfl) hf
      (fun v hv j _ hj => by simpa only [pow_one] using hPair v hv j hj)
      hR hRange hBound (RE v) (mem_image_of_mem RE hv) j (by omega) hj

end CriticalCollapse.P66ExtA
