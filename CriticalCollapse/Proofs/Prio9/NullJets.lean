module

public import CriticalCollapse.Proofs.Bnc293.Compatibility
public import CriticalCollapse.Proofs.Bnc293.ReferenceData
public import CriticalCollapse.Proofs.LocexFrozen208.Bridge

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt LocexJet2 LocexLean Loc4 Loc4b

/-- Graph node BN-06, physical-carrier bridge:
the radial jet equations follow from the frozen double-null equations and
centre data on a closed centre triangle. No radial equation is an input. -/
theorem bn06_radial_equations {a b Λ : ℝ} (hab : a < b) (hΛ : Λ < 0)
    {W r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) W r φ)
    (hc : HasCenterData (centreTriangle a b) F W r φ) :
    LocexJet2.CentreJetEquations (rhoTDomain (centreTriangle a b)) (Icc a b) Λ
      (pullbackRhoT r) (pullbackRhoT W) (pullbackRhoT φ) F := by
  let D := centreTriangle a b
  let E := rhoTDomain D
  have hD := hs.2.1
  have hE := uniqueDiffOn_rhoTDomain hD
  have cw := hs.2.2.1
  have cr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have cp := hs.2.2.2.2.1
  have pos := hs.2.2.2.2.2.1
  have eqs := hs.2.2.2.2.2.2
  have firstR (q : ℝ × ℝ) (hq : q ∈ E) :=
    partialU_pullbackRhoT (hE q hq) (cr.differentiableOn (by norm_num) _ hq)
  have firstP (q : ℝ × ℝ) (hq : q ∈ E) :=
    partialU_pullbackRhoT (hE q hq) (cp.differentiableOn (by norm_num) _ hq)
  have timeR (q : ℝ × ℝ) (hq : q ∈ E) :=
    partialV_pullbackRhoT (hE q hq) (cr.differentiableOn (by norm_num) _ hq)
  have timeP (q : ℝ × ℝ) (hq : q ∈ E) :=
    partialV_pullbackRhoT (hE q hq) (cp.differentiableOn (by norm_num) _ hq)
  have wave {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 2 f D)
      (q : ℝ × ℝ) (hq : q ∈ E) :=
    waveOp_pullbackRhoT hD cf hq (mem_closure_interior_centreTriangle hab hq)
  refine ⟨fun q hq => pos _ hq, ?_, ?_, ?_, ?_⟩
  · intro q hq _
    rw [wave cr q hq, pullbackRhoT_apply, pullbackRhoT_apply, abs_of_neg hΛ]
    linear_combination -2 * (eqs _ hq).2.1
  · intro q hq _
    rw [wave cp q hq, firstR q hq, firstP q hq, timeR q hq, timeP q hq,
      pullbackRhoT_apply]
    linear_combination -2 * (eqs _ hq).1
  · intro q hq _
    have cl : ContDiffOn ℝ 2 (fun p => Real.log (W p)) D :=
      cw.log (fun p hp => (pos p hp).ne')
    change partialU E (partialU E (pullbackRhoT (fun p => Real.log (W p)))) q -
      partialV E (partialV E (pullbackRhoT (fun p => Real.log (W p)))) q = _
    rw [wave cl q hq, firstP q hq, timeP q hq, pullbackRhoT_apply, abs_of_neg hΛ]
    linear_combination -2 * (eqs _ hq).2.2.1
  · intro t ht
    have hp : (t,t) ∈ D := ⟨ht.1,le_rfl,ht.2⟩
    have he : (0,t) ∈ E := by simpa [E,rhoTDomain,rhoTInv] using hp
    obtain ⟨hv,hφ,hφu,hφv,hW,hWu,hWv⟩ := hc.2 (t,t) hp rfl
    have hz : ∀ s : ℝ, (s,s) ∈ D → r (s,s) = 0 := by
      intro s hs
      exact ((hc.1 (s,s) hs).2).2 rfl
    have hu : partialU D r (t,t) = -1/2 := by
      apply partialU_eq_neg_half_of_centre
        (cr.differentiableOn (by norm_num) _ hp) hz hp _ hv
      have hdiag : {s : ℝ | (s,s) ∈ D} = Icc a b := by
        ext s
        simp [D,centreTriangle]
      rw [hdiag]
      exact uniqueDiffOn_Icc hab t ht
    change partialU (centreTriangle a b) r (t,t) = -1/2 at hu
    have hρW := partialU_pullbackRhoT (hE _ he)
      (cw.differentiableOn (by norm_num) _ he)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simpa [pullbackRhoT,rhoTInv] using hz t hp
    · have hh := firstR (0,t) he
      norm_num [rhoTInv,hv,hu] at hh
      exact hh
    · simpa [pullbackRhoT,rhoTInv] using hW
    · simpa [rhoTInv,hWv,hWu] using hρW
    · simpa [pullbackRhoT,rhoTInv] using hφ
    · simpa [rhoTInv,hφv,hφu] using firstP (0,t) he

/-- Graph node BN-06, source-domain geometry:
the closed physical centre triangle has the regular half-domain geometry
required by the landed centre recursion, including its endpoints. -/
theorem bn06_jet_domain {a b : ℝ} (hab : a < b) :
    JetDomain (rhoTDomain (centreTriangle a b)) (Icc a b) := by
  have he : rhoTDomain (centreTriangle a b) = deltaJ a (b-a) := by
    rw [← SmallSet2.Unique.gtCt14Uniqueness_nullDomain]
    congr 2
    ring
  rw [he]
  have hd : 0 < b-a := sub_pos.mpr hab
  refine ⟨uniqueDiffOn_deltaJ a hd,subset_closure_interior_deltaJ a hd,
    fun _ hp => locexJet_interior_rho_pos hp,uniqueDiffOn_Icc hab,?_⟩
  intro t ht
  change 0 ≤ (0:ℝ) ∧ 0 ≤ (b-a)/2 ∧ a+0 ≤ t ∧ t ≤ a+(b-a)-0
  constructor
  · exact le_rfl
  constructor
  · positivity
  constructor <;> linarith [ht.1,ht.2]

/-- Graph node BN-06, outgoing constraint:
the actual one-sided outgoing traces of a frozen solution satisfy Ray v.
The identity is derived on the whole closed cone interval. -/
theorem bn06_cone_ray {a b c H Λ : ℝ} (hH : 0 < H)
    {W r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) W r φ)
    (hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 H) (centreTriangle a b)) :
    ∀ y ∈ Icc 0 H,
      derivWithin (fun z => Real.log (W (c,c+z))) (Icc 0 H) y *
        derivWithin (fun z => r (c,c+z)) (Icc 0 H) y =
      iteratedDerivWithin 2 (fun z => r (c,c+z)) (Icc 0 H) y +
        r (c,c+y) * (derivWithin (fun z => φ (c,c+z)) (Icc 0 H) y *
          derivWithin (fun z => φ (c,c+z)) (Icc 0 H) y) := by
  have cl := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  intro y hy
  have he := (GtMisc.gt22_pureRadius_equations hs (hm hy)).2
  have dr := Bnc293.bnc09RpLoc_trace_v hs.2.1 hH hm 1
    (hs.2.2.2.1.of_le (by norm_num)) y hy
  have dw := Bnc293.bnc09RpLoc_trace_v hs.2.1 hH hm 1 (cl.of_le (by norm_num)) y hy
  have dp := Bnc293.bnc09RpLoc_trace_v hs.2.1 hH hm 1
    (hs.2.2.2.2.1.of_le (by norm_num)) y hy
  have ddr := Bnc293.bnc09RpLoc_trace_v hs.2.1 hH hm 2
    (hs.2.2.2.1.of_le (by norm_num)) y hy
  simp only [iteratedDerivWithin_one,Function.iterate_one] at dr dw dp
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at ddr
  rw [← dr,← dw,← dp,← ddr] at he
  nlinarith only [he]

/-- Graph node BN-06, trace identification:
pure outgoing jets of an actual null-coordinate field are the iterated
within-domain derivatives of its trace on the closed cone. -/
theorem bn06_null_line_jets {D : Set (ℝ × ℝ)} {J : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hJ : UniqueDiffOn ℝ J) (c : ℝ)
    (hm : MapsTo (fun v : ℝ => (c,v)) J D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    ∀ v ∈ J, iteratedDerivWithin n (fun z => f (c,z)) J v =
      (partialV D)^[n] f (c,v) := by
  have hl (v : ℝ) : HasDerivWithinAt (fun z : ℝ => (c,z)) ((0:ℝ),1) J v :=
    (hasDerivWithinAt_const v J c).prodMk (hasDerivWithinAt_id v J)
  induction n with
  | zero => intro v hv; rfl
  | succ n ih =>
    have hn : ContDiffOn ℝ n f D := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hg : ContDiffOn ℝ 1 ((partialV D)^[n] f) D :=
      contDiffOn_iterate_dirD (e := (0,1)) hD n 1 (by simpa [Nat.add_comm] using hf)
    intro v hv
    rw [iteratedDerivWithin_succ,derivWithin_congr (ih hn) (ih hn v hv),
      Function.iterate_succ_apply']
    exact ((hg.differentiableOn one_ne_zero _ (hm hv)).hasFDerivWithinAt.comp_hasDerivWithinAt
      v (hl v) hm).derivWithin (hJ v hv)

/-- Graph node BN-06, physical constraint bridge:
the unshifted cone trace satisfies Ray v solely from the frozen solution. -/
theorem bn06_cone_ray_unshifted {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {W r φ : ℝ × ℝ → ℝ} {Λ c : ℝ}
    (hs : IsDoubleNullSolution 2 Λ D W r φ) (hJ : UniqueDiffOn ℝ J)
    (hm : MapsTo (fun v : ℝ => (c,v)) J D) :
    ∀ v ∈ J,
      derivWithin (fun z => Real.log (W (c,z))) J v *
        derivWithin (fun z => r (c,z)) J v =
      iteratedDerivWithin 2 (fun z => r (c,z)) J v +
        r (c,v) * (derivWithin (fun z => φ (c,z)) J v *
          derivWithin (fun z => φ (c,z)) J v) := by
  have cl := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  intro v hv
  have he := (GtMisc.gt22_pureRadius_equations hs (hm hv)).2
  have dr := bn06_null_line_jets hs.2.1 hJ c hm 1
    (hs.2.2.2.1.of_le (by norm_num)) v hv
  have dw := bn06_null_line_jets hs.2.1 hJ c hm 1 (cl.of_le (by norm_num)) v hv
  have dp := bn06_null_line_jets hs.2.1 hJ c hm 1
    (hs.2.2.2.2.1.of_le (by norm_num)) v hv
  have ddr := bn06_null_line_jets hs.2.1 hJ c hm 2
    (hs.2.2.2.1.of_le (by norm_num)) v hv
  simp only [iteratedDerivWithin_one,Function.iterate_one] at dr dw dp
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at ddr
  rw [← dr,← dw,← dp,← ddr] at he
  nlinarith only [he]

end CriticalCollapse.Prio9
