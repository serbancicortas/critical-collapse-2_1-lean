module

public import CriticalCollapse.Proofs.RiiEps.StripOutgoingRadius
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set GammaCe

/-- Graph node RIIE2-M (L.2686, L.2692): on the original closed cone,
the iterated outgoing derivative divided by the chart Jacobian agrees
with the iterated frozen partial of the strip field in the new chart.
The statement includes the two endpoints of the cone. -/
theorem strip_outgoing_jet_pullback {D : Set (ℝ × ℝ)} {u a b lo hi : ℝ}
    {w jac g : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hab : a < b)
    (hcone : ∀ y ∈ Icc lo hi, (u,y) ∈ D)
    (hmap : MapsTo w (Icc a b) (Icc lo hi))
    (hw : ∀ x ∈ Icc a b, HasDerivWithinAt w (jac x) (Icc a b) x)
    (hjac : ∀ x ∈ Icc a b, jac x ≠ 0)
    (htrace : ∀ x ∈ Icc a b, g x = f (u,w x))
    (j : ℕ) (hf : ContDiffOn ℝ j f D) :
    ∀ x ∈ Icc a b,
      ((fun h x => (jac x)⁻¹ * derivWithin h (Icc a b) x)^[j] g) x =
        ((partialV D)^[j] f) (u,w x) := by
  induction j with
  | zero => exact htrace
  | succ j ih =>
    have hf0 : ContDiffOn ℝ j f D := hf.of_le (by exact_mod_cast Nat.le_succ j)
    intro x hx
    have hfj : ContDiffOn ℝ 1 ((partialV D)^[j] f) D :=
      Calc.contDiffOn_iterate_partialV hD j 1 (by simpa [Nat.add_comm] using hf)
    have hd := GammaCe.trace_hasDerivWithinAt hcone
      (hfj.differentiableOn one_ne_zero _ (hcone _ (hmap hx)))
    have hcomp := hd.comp x (hw x hx) hmap
    have hcong := hcomp.congr (fun y hy => ih hf0 y hy) (ih hf0 x hx)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change (jac x)⁻¹ * derivWithin
      ((fun h x => (jac x)⁻¹ * derivWithin h (Icc a b) x)^[j] g) (Icc a b) x = _
    rw [hcong.derivWithin (uniqueDiffOn_Icc hab x hx)]
    field_simp [hjac x hx]

/-- Graph node RIIE2-M (STRIP2-CLOSE §3): the weighted outgoing
derivatives on the full exterior-data cone restrict to the negative
closed cone used by strip 2, including at zero. -/
theorem strip_outgoing_jet_restrict {I J : Set ℝ} {weight g : ℝ → ℝ}
    (hIJ : I ⊆ J) (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (j : ℕ) (hweight : ContDiffOn ℝ j weight J) (hg : ContDiffOn ℝ j g J) :
    EqOn ((fun h x => weight x * derivWithin h I x)^[j] g)
      ((fun h x => weight x * derivWithin h J x)^[j] g) I := by
  have reg (k : ℕ) : ∀ (m : ℕ) {g : ℝ → ℝ}, ContDiffOn ℝ (m + k : ℕ) weight J →
      ContDiffOn ℝ (m + k : ℕ) g J →
      ContDiffOn ℝ m ((fun h x => weight x * derivWithin h J x)^[k] g) J := by
    induction k with
    | zero =>
      intro m g _ h
      simpa using h
    | succ k ih =>
      intro m g hweight hg
      rw [Function.iterate_succ_apply']
      have hle : (m : WithTop ℕ∞) ≤ (↑(m + (k + 1)) : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_add_right m (k+1)
      have h₀ := ih (m+1)
        (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hweight)
        (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hg)
      exact (hweight.of_le hle).mul (h₀.derivWithin hJ (by push_cast; rfl))
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    have hle : (j : WithTop ℕ∞) ≤ (↑(j+1) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ j
    have hprev := ih (hweight.of_le hle) (hg.of_le hle)
    have h₀ := reg j 1 (by simpa [Nat.add_comm] using hweight) (by simpa [Nat.add_comm] using hg)
    intro x hx
    have hdx := ((h₀.differentiableOn one_ne_zero _ (hIJ hx)).hasDerivWithinAt).mono hIJ
    have hcong := hdx.congr (fun y hy => hprev hy) (hprev hx)
    simp only [Function.iterate_succ_apply']
    rw [hcong.derivWithin (hI x hx)]

/-- Graph node RIIE2-M (L.2686–2695): the prescribed exterior data
give the terminal scalar and radius jets through order three and the
log-lapse jets through order two in the actual strip chart. The
log-lapse trace uses the exact source cancellation. -/
theorem strip_prescribed_outgoing_jets {L uIn uEnd eps vC VC V0 a : ℝ}
    (hu : uIn ≤ uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    {D : NonCollapsingInteriorData uEnd eps L}
    (E : NonCollapsingExteriorData D vC VC V0) :
    let I := Icc VC V0
    let gamma := fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)
    let jac := fun V => (2*|uEnd|^a/gamma V)^(eps*(2-eps))
    let w := Rrx294.tildeV eps a |uEnd| gamma
    let Q := strip uIn uEnd (w VC)
    let out := RrChainC.outgoingDerivative eps a |uEnd| gamma I
    ∀ O r phi : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 L Q O r phi →
    (∀ V ∈ Icc VC 0, r (uEnd,w V) = E.radiusEps (uEnd,V)) →
    (∀ V ∈ Icc VC 0, phi (uEnd,w V) = E.phiEps (uEnd,V)) →
    (∀ V ∈ Icc VC 0, O (uEnd,w V) = E.OmegaEpsSq (uEnd,V)/jac V) →
    ∀ V ∈ Icc VC 0,
      (∀ j : ℕ, j ≤ 3 →
        ((partialV Q)^[j] r) (uEnd,w V) = (out^[j] (fun x => E.radiusEps (uEnd,x))) V ∧
        ((partialV Q)^[j] phi) (uEnd,w V) = (out^[j] (fun x => E.phiEps (uEnd,x))) V) ∧
      (∀ j : ℕ, j ≤ 2 →
        ((partialV Q)^[j] (fun p => Real.log (O p))) (uEnd,w V) =
          (out^[j] (fun x => Real.log (E.OmegaEpsSq (uEnd,x)/jac x))) V) := by
  intro I gamma jac w Q out O r phi hsol hR hP hO
  let Ineg := Icc VC (0 : ℝ)
  have hsub : Ineg ⊆ I := Icc_subset_Icc le_rfl hV0
  have hjpos (x : ℝ) (hx : x ∈ I) : 0 < 2*|uEnd|^a/gamma x :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
      (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hx)) (E.dRadius_pos x hx))
  have hjac (x : ℝ) (hx : x ∈ I) : 0 < jac x := Real.rpow_pos_of_pos (hjpos x hx) _
  have hw (x : ℝ) (hx : x ∈ Ineg) : HasDerivWithinAt w (jac x) Ineg x :=
    ((RrChainC.renormalizedCoordinate (a := a) E hVC.le hV0 (hsub hx)).2.2.2.2).mono hsub
  obtain ⟨hmono,_⟩ := RrChainC.renormalizedCoordinate_strictMono (a := a) E hVC.le hV0
  have hw0 : w 0 = 0 := by simp [w, Rrx294.tildeV]
  have hmap : MapsTo w Ineg (Icc (w VC) 0) := by
    intro x hx
    have hleft : VC ∈ I := ⟨le_rfl,hVC.le.trans hV0⟩
    have hright : (0 : ℝ) ∈ I := ⟨hVC.le,hV0⟩
    exact ⟨hmono.monotoneOn hleft (hsub hx) hx.1,
      hw0 ▸ hmono.monotoneOn (hsub hx) hright hx.2⟩
  have hweight : ContDiffOn ℝ 3 (fun x => (jac x)⁻¹) I := by
    have hRv := Calc.contDiffOn_partialV E.solution.2.1 E.solution.2.2.2.1
    have hgamma : ContDiffOn ℝ 3 gamma I :=
      (E.solution.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn E.cone).div
        (hRv.comp (contDiff_const.prodMk contDiff_id).contDiffOn E.cone)
        (fun x hx => (E.dRadius_pos x hx).ne')
    have hb : ContDiffOn ℝ 3 (fun V => 2*|uEnd|^a/gamma V) I :=
      contDiffOn_const.div hgamma
        (fun x hx => (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hx))
          (E.dRadius_pos x hx)).ne')
    exact (hb.rpow_const_of_ne (fun x hx => (hjpos x hx).ne')).inv
      (fun x hx => (hjac x hx).ne')
  have transfer (j : ℕ) (hj : j ≤ 3) {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
      (hf : ContDiffOn ℝ j f Q) (hg : ContDiffOn ℝ j g I)
      (ht : ∀ x ∈ Ineg, g x = f (uEnd,w x)) :
      ∀ x ∈ Ineg, ((partialV Q)^[j] f) (uEnd,w x) = (out^[j] g) x := by
    intro x hx
    have hpull := strip_outgoing_jet_pullback hsol.2.1 hVC
      (fun y hy => show (uEnd,y) ∈ Q from ⟨⟨hu,le_rfl⟩,hy⟩)
      hmap hw (fun y hy => (hjac y (hsub hy)).ne') ht j hf x hx
    have hrest := strip_outgoing_jet_restrict hsub (uniqueDiffOn_Icc hVC)
      (uniqueDiffOn_Icc E.hVCV0) j (hweight.of_le (by exact_mod_cast hj)) hg hx
    exact hpull.symm.trans hrest
  have hlog (x : ℝ) (hx : x ∈ I) :
      Real.log (E.OmegaEpsSq (uEnd,x)/jac x) =
        Real.log (|uEnd|^(-a*eps*(2-eps))*E.OmegaSq (uEnd,x)) :=
    congrArg Real.log
      (RrChainC.renormalizedCoordinate (a := a) E hVC.le hV0 hx).2.2.1
  have hG : ContDiffOn ℝ 3 (fun x => Real.log (E.OmegaEpsSq (uEnd,x)/jac x)) I := by
    have hdata := E.solution.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn E.cone
    have hprod : ContDiffOn ℝ 3 (fun x => |uEnd|^(-a*eps*(2-eps))*E.OmegaSq (uEnd,x)) I :=
      contDiffOn_const.mul hdata
    exact (hprod.log (fun x hx => (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _)
      (E.solution.2.2.2.2.2.1 _ (E.cone x hx))).ne')).congr hlog
  intro V hV
  refine ⟨?_,?_⟩
  · intro j hj
    have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    refine ⟨transfer j hj (hsol.2.2.2.1.of_le (hj'.trans (by norm_num))) ?_
        (fun x hx => (hR x hx).symm) V hV,
      transfer j hj (hsol.2.2.2.2.1.of_le hj') ?_ (fun x hx => (hP x hx).symm) V hV⟩
    · exact (E.solutionEps.2.2.2.1.of_le (hj'.trans (by norm_num))).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn E.coneEps
    · exact (E.solutionEps.2.2.2.2.1.of_le hj').comp
        (contDiff_const.prodMk contDiff_id).contDiffOn E.coneEps
  · intro j hj
    have hj3 : j ≤ 3 := hj.trans (by norm_num)
    have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj3
    exact transfer j hj3
      ((hsol.2.2.1.log (fun x hx => (hsol.2.2.2.2.2.1 x hx).ne')).of_le hj')
      (hG.of_le hj') (fun x hx => congrArg Real.log (hO x hx).symm) V hV

end CriticalCollapse.RiiEps
