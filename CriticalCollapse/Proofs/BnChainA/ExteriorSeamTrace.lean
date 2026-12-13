module

public import CriticalCollapse.Proofs.BnChainB.Backward
public import CriticalCollapse.Proofs.C3xCont212.Collar
public import CriticalCollapse.Proofs.P66ExtB.IntegralCoordinate
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set BnChainB Geom LocRi191 C3xCont212 DoubleNull Elem

private theorem p66_cone_derivative {a lo hi : ℝ} (hlohi : lo < hi)
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} (hr : DifferentiableOn ℝ r D)
    (hcone : MapsTo (fun v : ℝ => (a,v)) (Icc lo hi) D)
    {v : ℝ} (hv : v ∈ Icc lo hi) :
    derivWithin (fun t => r (a,t)) (Icc lo hi) v = partialV D r (a,v) := by
  have hline : HasDerivWithinAt (fun t : ℝ => (a,t)) (0,1) (Icc lo hi) v := by
    simpa using (hasDerivWithinAt_const v (Icc lo hi) a).prodMk
      (hasDerivWithinAt_id v (Icc lo hi))
  have hfr := (hr _ (hcone hv)).hasFDerivWithinAt
  exact (hfr.comp_hasDerivWithinAt v hline hcone).derivWithin (uniqueDiffOn_Icc hlohi v hv)

/-- BNASM-B2 (TeX L.2686–2689). The
P66 coordinate agrees with the literal second-strip integral on
its negative closed interval. The equality uses the background
radius partial on the source domain, including at the zero ray. -/
theorem bnasm_p66_coordinate_eq_strip {n : ℕ} {a lo hi ε : ℝ}
    (hlo : lo < 0) (hhi : 0 < hi)
    {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ} (hr : DifferentiableOn ℝ r D)
    (hcone : MapsTo (fun v : ℝ => (a,v)) (Icc lo hi) D) :
    let γ := fun v => Ω (a,v)/derivWithin (fun t => r (a,t)) (Icc lo hi) v
    EqOn (fun v => ∫ t in (0 : ℝ)..v, (2*|a|^(b0c n^2)/γ t)^(ε*(2-ε)))
      (Rrx294.tildeV ε (b0c n^2) |a| (fun v => Ω (a,v)/partialV D r (a,v)))
      (Icc lo 0) := by
  intro γ v hv
  unfold Rrx294.tildeV
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_ge hv.2] at ht
  have htI : t ∈ Icc lo hi := ⟨hv.1.trans ht.1,ht.2.trans hhi.le⟩
  simp only [γ,p66_cone_derivative (hlo.trans hhi) hr hcone htI]

/-- BNASM-B2. The P66 outgoing coordinate
with the radius differentiated on the entire source cone is C4 across
zero. Its positive Jacobian follows from the background lapse and
radius slope on that cone. -/
theorem bnasm_p66_full_integral_chart {n : ℕ} {a lo hi ε : ℝ}
    (ha : a < 0) (hlo : lo < 0) (hhi : 0 < hi)
    {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hcone : MapsTo (fun v : ℝ => (a,v)) (Icc lo hi) D)
    (hΩ : ContDiffOn ℝ 3 Ω D) (hr : ContDiffOn ℝ 4 r D)
    (hΩpos : ∀ v ∈ Icc lo hi, 0 < Ω (a,v))
    (hrpos : ∀ v ∈ Icc lo hi, 0 < partialV D r (a,v)) :
    let I := Icc lo hi
    let γ := fun v => Ω (a,v)/derivWithin (fun t => r (a,t)) I v
    let W := fun v => ∫ t in (0 : ℝ)..v, (2*|a|^(b0c n^2)/γ t)^(ε*(2-ε))
    W lo < 0 ∧ W 0 = 0 ∧ 0 < W hi ∧
      IsIncrDiffeoOn 4 W (Function.invFunOn W I) I (Icc (W lo) (W hi)) := by
  intro I γ W
  have hpartial {v : ℝ} (hv : v ∈ I) :
      derivWithin (fun t => r (a,t)) I v = partialV D r (a,v) :=
    p66_cone_derivative (hlo.trans hhi) (hr.differentiableOn (by norm_num)) hcone hv
  have hslice : ContDiffOn ℝ 3 (fun v : ℝ => (a,v)) I := by fun_prop
  have hr' := (Calc.contDiffOn_partialV hD hr).comp hslice hcone
  have hΩ' := hΩ.comp hslice hcone
  have hγ : ContDiffOn ℝ 3 γ I := by
    exact (hΩ'.div hr' (fun v hv => (hrpos v hv).ne')).congr (fun v hv => by
      simp only [γ,hpartial hv,Function.comp_def,Pi.div_apply])
  have hγpos (v : ℝ) (hv : v ∈ I) : 0 < γ v := by
    dsimp only [γ]
    rw [hpartial hv]
    exact div_pos (hΩpos v hv) (hrpos v hv)
  have hbase (v : ℝ) (hv : v ∈ I) : 0 < 2*|a|^(b0c n^2)/γ v :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)) (hγpos v hv)
  let g := fun v => (2*|a|^(b0c n^2)/γ v)^(ε*(2-ε))
  have hg : ContDiffOn ℝ 3 g I :=
    (contDiffOn_const.div hγ (fun v hv => (hγpos v hv).ne')).rpow_const_of_ne
      (fun v hv => (hbase v hv).ne')
  have hgpos : ∀ v ∈ I, 0 < g v := fun v hv => Real.rpow_pos_of_pos (hbase v hv) _
  obtain ⟨h0,_,hImage,hW,_,_,_,_,hDeriv,_⟩ :=
    P66ExtB.integralCoordinate_chart hlo.le hhi hg hgpos
  have hDiff := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show I.Nontrivial from ⟨lo,⟨le_rfl,(hlo.trans hhi).le⟩,
      hi,⟨(hlo.trans hhi).le,le_rfl⟩,(hlo.trans hhi).ne⟩)
    hW (by norm_num) (fun v hv => (hDeriv v hv).symm ▸ hgpos v hv)
  change IsIncrDiffeoOn 4 W _ I (W '' I) at hDiff
  rw [hImage] at hDiff
  have h0I : (0 : ℝ) ∈ I := ⟨hlo.le,hhi.le⟩
  have hLeft := hDiff.strictMonoOn ⟨le_rfl,(hlo.trans hhi).le⟩ h0I hlo
  have hRight := hDiff.strictMonoOn h0I ⟨(hlo.trans hhi).le,le_rfl⟩ hhi
  change W 0 = 0 at h0
  rw [h0] at hLeft hRight
  exact ⟨hLeft,h0,hRight,hDiff⟩

/-- BNASM-B2. Restricting the forward
coordinate before taking its inverse leaves the inverse unchanged on
the smaller image interval. In particular the common-coordinate map
composed with that inverse is unchanged there. -/
theorem bnasm_p66_restrict_inverse {W Wsub F Fsub H : ℝ → ℝ}
    {I Isub J Jsub : Set ℝ}
    (hW : IsIncrDiffeoOn 4 W F I J) (hsub : IsIncrDiffeoOn 4 Wsub Fsub Isub Jsub)
    (hI : Isub ⊆ I) (hEq : EqOn Wsub W Isub) :
    EqOn (H ∘ Fsub) (H ∘ F) Jsub := by
  intro w hw
  have hV := hsub.mapsTo_inv hw
  have hFw : W (Fsub w) = w := (hEq hV).symm.trans (hsub.rightInvOn hw)
  have hInv := hW.leftInvOn (hI hV)
  rw [hFw] at hInv
  exact congrArg H hInv.symm

/-- BNASM-B2.
The two restrictions of the same native-to-common coordinate give the
same pulled-back lapse on the incoming exterior ray. This uses the
within-interval derivatives of the two charts at their common endpoint. -/
theorem bnasm_p66_seam_lapse {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi)
    {χ χLeft χRight : ℝ → ℝ} (hχ : DifferentiableOn ℝ χ (Icc lo hi))
    (hleft : EqOn χLeft χ (Icc lo 0)) (hright : EqOn χRight χ (Icc 0 hi))
    (Ω : ℝ × ℝ → ℝ) (u : ℝ) :
    paperChartLapse (Icc lo 0) χLeft Ω (u,0) =
      paperChartLapse (Icc 0 hi) χRight Ω (u,0) := by
  have h0L : (0 : ℝ) ∈ Icc lo 0 := ⟨hlo.le,le_rfl⟩
  have h0R : (0 : ℝ) ∈ Icc 0 hi := ⟨le_rfl,hhi.le⟩
  have hd := hχ 0 ⟨hlo.le,hhi.le⟩
  have hDL := derivWithin_subset (Icc_subset_Icc le_rfl hhi.le)
    (uniqueDiffOn_Icc hlo 0 h0L) hd
  have hDR := derivWithin_subset (Icc_subset_Icc hlo.le le_rfl)
    (uniqueDiffOn_Icc hhi 0 h0R) hd
  unfold paperChartLapse
  rw [hleft h0L,hright h0R,derivWithin_congr hleft (hleft h0L),
    derivWithin_congr hright (hright h0R),hDL,hDR]

/-- BNASM-B2.
For a native exterior development with the P66 rectangle datum, the
second-strip trace yields the incoming agreement with the common
development. The upper corner uses the outgoing datum, as prescribed
by `rectangleDatum`. Both traces include their closed endpoints. -/
theorem bnasm_p66_rectangle_traces {Λ uIn a lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi)
    {χ χLeft χRight : ℝ → ℝ} (hχ : DifferentiableOn ℝ χ (Icc lo hi))
    (hleft : EqOn χLeft χ (Icc lo 0)) (hright : EqOn χRight χ (Icc 0 hi))
    {Ωd rd φd Ωstrip rstrip φstrip : ℝ × ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    (hL : ∀ w ∈ Icc 0 hi, Real.exp (XL w).2.1 =
        paperChartLapse (Icc 0 hi) χRight Ωd (a,w) ∧
      (XL w).1 = paperChartField χRight rd (a,w) ∧
      (XL w).2.2 = paperChartField χRight φd (a,w))
    (hstrip : ∀ u ∈ Icc uIn a, 0 < Ωstrip (u,0) ∧
      Ωstrip (u,0) = paperChartLapse (Icc lo 0) χLeft Ωd (u,0) ∧
      rstrip (u,0) = paperChartField χLeft rd (u,0) ∧
      φstrip (u,0) = paperChartField χLeft φd (u,0)) :
    let XB := fun u => (rstrip (u,0),Real.log (Ωstrip (u,0)),φstrip (u,0))
    ∀ (m : BackwardDevelopment 2 Λ (kR uIn a 0 hi) (dataR uIn a 0 hi) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum a XB XL p).2.1)
      (fun p => (rectangleDatum a XB XL p).1)
      (fun p => (rectangleDatum a XB XL p).2.2)),
    ∀ p ∈ dataR uIn a 0 hi,
      m.lapse p = paperChartLapse (Icc 0 hi) χRight Ωd p ∧
      m.radius p = paperChartField χRight rd p ∧ m.scalar p = paperChartField χRight φd p := by
  intro XB m p hp
  have hΩ := m.data.1 hp
  have hr := m.data.2.1 hp
  have hφ := m.data.2.2 hp
  change m.lapse p = Real.exp (rectangleDatum a XB XL p).2.1 at hΩ
  change m.radius p = (rectangleDatum a XB XL p).1 at hr
  change m.scalar p = (rectangleDatum a XB XL p).2.2 at hφ
  rw [hΩ,hr,hφ]
  rcases p with ⟨u,w⟩
  by_cases hu : u = a
  · have hw : w ∈ Icc 0 hi := by
      rcases hp with h | h
      · exact h.2
      · have hw0 : w = 0 := h.2
        rw [hw0]
        exact ⟨le_rfl,hhi.le⟩
    subst u
    simpa only [rectangleDatum,ite_true] using hL w hw
  · obtain ⟨huIn,hw⟩ := hp.resolve_left (fun h => hu h.1)
    change w = 0 at hw
    subst w
    obtain ⟨hpos,hΩs,hrs,hφs⟩ := hstrip u huIn
    have hχ0 := (hleft (show (0 : ℝ) ∈ Icc lo 0 from ⟨hlo.le,le_rfl⟩)).trans
      (hright (show (0 : ℝ) ∈ Icc 0 hi from ⟨le_rfl,hhi.le⟩)).symm
    simp only [rectangleDatum,hu,ite_false,XB,Real.exp_log hpos]
    refine ⟨hΩs.trans (bnasm_p66_seam_lapse hlo hhi hχ hleft hright Ωd u),?_,?_⟩
    · simpa only [paperChartField,hχ0] using hrs
    · simpa only [paperChartField,hχ0] using hφs

end CriticalCollapse.BnChainA
