module

public import CriticalCollapse.Proofs.BnChainA.MaximalRegionalRestriction
public import CriticalCollapse.Proofs.BnChainB.ChartDomain
public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set Geom LocRi191 BnChainB DoubleNull

/-- BNASM-B2 and BNASM-C0. Restrict the
same backward development to an attained rectangle and express it in its
native null chart. Both radius partials refer to the actual development
on the common-coordinate side, including the two characteristic edges. -/
theorem bnasm_native_contained_rectangle {Λ uIn a X lo hi : ℝ}
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X) centerLine A Ωd rd φd)
    {χ χi : ℝ → ℝ} (hwidth : lo < hi)
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc lo hi) (Icc (χ lo) (χ hi)))
    {u : ℝ} (hu : u < a) (hseam : a < χ lo) (hp : (u,χ hi) ∈ d.domain) :
    let J := Icc lo hi
    let Q := kR u a lo hi
    let Ω := paperChartLapse J χ d.lapse
    let r := paperChartField χ d.radius
    let φ := paperChartField χ d.scalar
    IsDoubleNullSolution 3 Λ Q Ω r φ ∧
    (∀ q ∈ Q, (q.1,χ q.2) ∈ d.domain ∧ 0 < r q) ∧
    (∀ q ∈ Q,
      partialU Q r q = partialU d.domain d.radius (q.1,χ q.2) ∧
      partialV Q r q = derivWithin χ J q.2 * partialV d.domain d.radius (q.1,χ q.2)) := by
  intro J Q Ω r φ
  let I := Icc u a
  let J' := Icc (χ lo) (χ hi)
  let Q' := kR u a (χ lo) (χ hi)
  have hlo : lo ∈ J := ⟨le_rfl,hwidth.le⟩
  have hhi : hi ∈ J := ⟨hwidth.le,le_rfl⟩
  obtain ⟨hsub,hs,hpos,hdu,hdv⟩ :=
    bnasmB2_contained_rectangle d hp hu hseam (hχ.strictMonoOn hlo hhi hwidth)
  have hChart := bn05_chart_from_diffeo ordConnected_Icc
    (show I.Nontrivial from ⟨u,⟨le_rfl,hu.le⟩,a,⟨hu.le,le_rfl⟩,hu.ne⟩)
    hχ (show Q' ⊆ I ×ˢ J' from Subset.rfl)
  have hQ : paperChartDomain I J χ Q' = Q := by
    ext q
    exact ⟨fun h => h.1,fun h => ⟨h,h.1,hχ.mapsTo h.2⟩⟩
  rw [hQ] at hChart
  have hsol : IsDoubleNullSolution 3 Λ Q Ω r φ :=
    hQ ▸ bn05_paper_representation (hQ.symm ▸ hChart) hs
  refine ⟨hsol,?_,?_⟩
  · intro q hq
    have hq' : (q.1,χ q.2) ∈ Q' := ⟨hq.1,hχ.mapsTo hq.2⟩
    exact ⟨hsub hq',hpos _ hq'⟩
  · intro q hq
    have hq' : (q.1,χ q.2) ∈ Q' := ⟨hq.1,hχ.mapsTo hq.2⟩
    have h := partials_r_of_reparam (k := 3) hChart (by norm_num)
      hsol.2.1 (hsol.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hq
    have hid := (hasDerivWithinAt_id q.1 I).derivWithin (uniqueDiffOn_Icc hu q.1 hq.1)
    have hInv := hχ.derivWithin_inv_mul (by norm_num) hq.2
    have huEq := h.1
    have hvEq := h.2
    change partialU Q' d.radius (q.1,χ q.2) =
      derivWithin id I q.1 * partialU Q r q at huEq
    change partialV Q' d.radius (q.1,χ q.2) =
      derivWithin χi J' (χ q.2) * partialV Q r q at hvEq
    rw [hid,one_mul,hdu hq'] at huEq
    refine ⟨huEq.symm,?_⟩
    rw [← hdv hq',hvEq,← mul_assoc,mul_comm (derivWithin χ J q.2),hInv,one_mul]

/-- BNASM-B2 and BNASM-C0. Restrict a
native chart to a nondegenerate attained subinterval. Its inverse is the
same function and its within-interval Jacobian is unchanged at both ends. -/
theorem bnasm_native_chart_restrict {J J' : Set ℝ} {χ χi : ℝ → ℝ}
    (hχ : IsIncrDiffeoOn 4 χ χi J J') {lo hi : ℝ}
    (hlo : lo ∈ J) (hhi : hi ∈ J) (hwidth : lo < hi) :
    IsIncrDiffeoOn 4 χ χi (Icc lo hi) (Icc (χ lo) (χ hi)) ∧
      EqOn (derivWithin χ (Icc lo hi)) (derivWithin χ J) (Icc lo hi) := by
  have hsub : Icc lo hi ⊆ J := fun _ h => hχ.ordConnected.out hlo hhi h
  have hsub' : Icc (χ lo) (χ hi) ⊆ J' :=
    fun _ h => hχ.ordConnected'.out (hχ.mapsTo hlo) (hχ.mapsTo hhi) h
  have hinv : MapsTo χi (Icc (χ lo) (χ hi)) (Icc lo hi) := by
    intro y hy
    have hj := hχ.mapsTo_inv (hsub' hy)
    have he := hχ.rightInvOn (hsub' hy)
    refine ⟨?_,?_⟩
    · by_contra! h
      exact (not_lt_of_ge hy.1) (he ▸ hχ.strictMonoOn hj hlo h)
    · by_contra! h
      exact (not_lt_of_ge hy.2) (he ▸ hχ.strictMonoOn hhi hj h)
  refine ⟨⟨ordConnected_Icc,ordConnected_Icc,
    ⟨lo,⟨le_rfl,hwidth.le⟩,hi,⟨hwidth.le,le_rfl⟩,hwidth.ne⟩,?_,hinv,
    fun _ h => hχ.leftInvOn (hsub h),fun _ h => hχ.rightInvOn (hsub' h),
    hχ.contDiffOn.mono hsub,hχ.contDiffOn_inv.mono hsub',hχ.strictMonoOn.mono hsub⟩,?_⟩
  · intro x hx
    exact ⟨hχ.strictMonoOn.monotoneOn hlo (hsub hx) hx.1,
      hχ.strictMonoOn.monotoneOn (hsub hx) hhi hx.2⟩
  · intro x hx
    exact ((hχ.hasDerivWithinAt (by norm_num) (hsub hx)).mono hsub).derivWithin
      (uniqueDiffOn_Icc hwidth x hx)

/-- BNASM-B2 and BNASM-C0. A native
regional solution of the attained incoming and outgoing traces agrees with
the same maximal-development fields. Its radius derivatives and lapse
therefore supply the corresponding rows of the common development with
the exact lapse and radius Jacobian, including at the closed corners. -/
theorem bnasm_native_contained_identification {Λ uIn a X lo hi : ℝ}
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X) centerLine A Ωd rd φd)
    {J J' : Set ℝ} {χ χi : ℝ → ℝ} (hwidth : lo < hi)
    (hχ : IsIncrDiffeoOn 4 χ χi J J') (hlo : lo ∈ J) (hhi : hi ∈ J)
    {u : ℝ} (hu : u < a) (hseam : a < χ lo) (hp : (u,χ hi) ∈ d.domain)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (kR u a lo hi) Ω r φ)
    (hpos : ∀ q ∈ kR u a lo hi, 0 < r q)
    (htrace : ∀ q ∈ dataR u a lo hi,
      Ω q = paperChartLapse J χ d.lapse q ∧
      r q = paperChartField χ d.radius q ∧ φ q = paperChartField χ d.scalar q) :
    ∀ q ∈ kR u a lo hi,
      Ω q = paperChartLapse J χ d.lapse q ∧
      r q = paperChartField χ d.radius q ∧ φ q = paperChartField χ d.scalar q ∧
      partialU (kR u a lo hi) r q = partialU d.domain d.radius (q.1,χ q.2) ∧
      partialV (kR u a lo hi) r q =
        derivWithin χ J q.2 * partialV d.domain d.radius (q.1,χ q.2) := by
  let Q := kR u a lo hi
  let Js := Icc lo hi
  let Ωs := paperChartLapse Js χ d.lapse
  let rs := paperChartField χ d.radius
  let φs := paperChartField χ d.scalar
  obtain ⟨hchart,hJac⟩ := bnasm_native_chart_restrict hχ hlo hhi hwidth
  obtain ⟨hs,hcover,hpart⟩ := bnasm_native_contained_rectangle d hwidth hchart hu hseam hp
  have hLapse (q : ℝ × ℝ) (hq : q.2 ∈ Js) :
      Ωs q = paperChartLapse J χ d.lapse q := by
    unfold Ωs paperChartLapse
    rw [hJac hq]
  have hout (v : ℝ) (hv : v ∈ uIcc lo hi) :
      Ω (a,v) = Ωs (a,v) ∧ r (a,v) = rs (a,v) ∧ φ (a,v) = φs (a,v) := by
    rw [uIcc_of_le hwidth.le] at hv
    rw [hLapse (a,v) hv]
    exact htrace (a,v) (Or.inl ⟨rfl,hv⟩)
  have hin (v : ℝ) (hv : v ∈ uIcc a u) :
      Ω (v,lo) = Ωs (v,lo) ∧ r (v,lo) = rs (v,lo) ∧ φ (v,lo) = φs (v,lo) := by
    rw [uIcc_of_ge hu.le] at hv
    rw [hLapse (v,lo) ⟨le_rfl,hwidth.le⟩]
    exact htrace (v,lo) (Or.inr ⟨hv,rfl⟩)
  have hQ : uIcc a u ×ˢ uIcc lo hi = Q := by
    rw [uIcc_of_ge hu.le,uIcc_of_le hwidth.le]
    rfl
  have hId := Bnc181.bnc04_rectangle_eq hu.ne' hwidth.ne
    (gtContU_solution_two hsol) (gtContU_solution_two hs) hQ.le
    (fun q hq => hpos q (hQ.le hq)) (fun q hq => (hcover q (hQ.le hq)).2) hout hin
  rw [hQ] at hId
  have hr : EqOn r rs Q := fun q hq => (hId q hq).2.1
  intro q hq
  obtain ⟨hΩ,hr',hφ⟩ := hId q hq
  obtain ⟨hu',hv'⟩ := hpart q hq
  refine ⟨hΩ.trans (hLapse q hq.2),hr',hφ,?_,?_⟩
  · exact (Calc.partialU_congr hr hq).trans hu'
  · exact (Calc.partialV_congr hr hq).trans (hv'.trans (by rw [hJac hq.2]))

/-- BNASM-B2 and BNASM-C0. Put the regional
radius and lapse back in the actual common chart using the old-V interval
and the native coordinate. The local upper lapse and lower outgoing
radius estimates then use the same positive Jacobian factor, even when
the native rectangle stops short of the end of the natural width. -/
theorem bnasm_source_native_rectangle_bounds {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn a X vStar Vlo Vhi : ℝ} (hStar : vStar < 0) (hV : Vlo < Vhi)
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X) centerLine A Ωd rd φd)
    {W : ℝ → ℝ}
    (hW : IsIncrDiffeoOn 4 W (Function.invFunOn W (Icc Vlo Vhi))
      (Icc Vlo Vhi) (Icc (W Vlo) (W Vhi))) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc Vlo Vhi
    let Jw := Icc (W Vlo) (W Vhi)
    let F := Function.invFunOn W J
    let χ := H ∘ F
    ∀ {u lo hi : ℝ}, u < a → lo ∈ Jw → hi ∈ Jw → lo < hi →
    a < χ lo → (u,χ hi) ∈ d.domain →
    let Q := kR u a lo hi
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 3 Λ Q Ω r φ → (∀ q ∈ Q, 0 < r q) →
    (∀ q ∈ dataR u a lo hi, Ω q = paperChartLapse Jw χ d.lapse q ∧
      r q = paperChartField χ d.radius q ∧ φ q = paperChartField χ d.scalar q) →
    ∀ q ∈ Q, ∀ M c : ℝ, Ω q ≤ M → c ≤ partialV Q r q →
      let K := derivWithin W J (F q.2) / derivWithin H J (F q.2)
      d.lapse (q.1,χ q.2) ≤ K*M ∧ K*c ≤ partialV d.domain d.radius (q.1,χ q.2) := by
  intro H J Jw F χ u lo hi hu hlo hhi hw hseam hp Q Ω r φ hsol hpos htrace q hq M c hM hc K
  have hH := (bnc01_common_compact_charts hn hStar hV).1
  have hχ := bnc01_diffeomorphism_comp hW.symm hH
  obtain ⟨hΩ,_,_,_,hr⟩ :=
    bnasm_native_contained_identification d hw hχ hlo hhi hu hseam hp hsol hpos htrace q hq
  have hqw : q.2 ∈ Jw := hχ.ordConnected.out hlo hhi hq.2
  have hqV : F q.2 ∈ J := hW.mapsTo_inv hqw
  have hder := (hH.hasDerivWithinAt (by norm_num) hqV).comp q.2
    (hW.symm.hasDerivWithinAt (by norm_num) hqw) hW.mapsTo_inv
  have hJ : derivWithin χ Jw q.2 =
      derivWithin H J (F q.2) * (derivWithin W J (F q.2))⁻¹ := by
    rw [hder.derivWithin (hW.uniqueDiffOn' _ hqw),hW.derivWithin_inv_eq (by norm_num) hqw]
  have hWp := hW.derivWithin_pos (by norm_num) hqV
  have hHp := hH.derivWithin_pos (by norm_num) hqV
  have hK : 0 < K := div_pos hWp hHp
  have hcancel : K * derivWithin χ Jw q.2 = 1 := by
    rw [hJ]
    dsimp only [K]
    rw [← mul_assoc,div_mul_cancel₀ _ hHp.ne',mul_inv_cancel₀ hWp.ne']
  have hΩ' : K*Ω q = d.lapse (q.1,χ q.2) := by
    rw [hΩ]
    change K * (d.lapse (q.1,χ q.2) * derivWithin χ Jw q.2) = _
    rw [mul_left_comm,hcancel,mul_one]
  have hr' : K*partialV Q r q = partialV d.domain d.radius (q.1,χ q.2) := by
    rw [hr,← mul_assoc,hcancel,one_mul]
  exact ⟨hΩ' ▸ mul_le_mul_of_nonneg_left hM hK.le,
    hr' ▸ mul_le_mul_of_nonneg_left hc hK.le⟩

end CriticalCollapse.BnChainA
