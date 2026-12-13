module

public import CriticalCollapse.Proofs.NonColl.RealCovariance
public import CriticalCollapse.Proofs.BnChainB.Backward
public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets
public import CriticalCollapse.Proofs.Gt36P.Bondi
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Function Gt36 RiiEps RiiX2 BnChainB DoubleNull Geom LocRi191

/-- An outgoing-coordinate pullback preserves the incoming partial and
multiplies the outgoing partial by the within-interval Jacobian.
Both identities hold on the closed chart, including the endpoints. -/
private theorem physicalOutgoingPartials
    {S D : Set (ℝ × ℝ)} {J : Set ℝ} {χ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hJ : MapsTo Prod.snd S J)
    (hχ : DifferentiableOn ℝ χ J) (hf : DifferentiableOn ℝ f D)
    (hMap : MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) S D) :
    ∀ p ∈ S,
      partialU S (paperChartField χ f) p = partialU D f (p.1,χ p.2) ∧
      partialV S (paperChartField χ f) p =
        derivWithin χ J p.2 * partialV D f (p.1,χ p.2) := by
  intro p hp
  have hχp := (hχ _ (hJ hp)).hasDerivWithinAt
  have hfst : HasFDerivWithinAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) S p :=
    hasFDerivAt_fst.hasFDerivWithinAt
  have hsnd : HasFDerivWithinAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) S p :=
    hasFDerivAt_snd.hasFDerivWithinAt
  have hF := hfst.prodMk (hχp.comp_hasFDerivWithinAt p hsnd hJ)
  have hEq := ((hf _ (hMap hp)).hasFDerivWithinAt.comp p hF hMap).fderivWithin (hS _ hp)
  change fderivWithin ℝ (paperChartField χ f) S p = _ at hEq
  constructor
  · unfold partialU
    rw [hEq]
    simp [ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  · unfold partialV
    rw [hEq]
    change fderivWithin ℝ f D (p.1,χ p.2) (0,derivWithin χ J p.2 * 1) = _
    rw [mul_one,show (0,derivWithin χ J p.2) = derivWithin χ J p.2 • ((0,1) : ℝ × ℝ)
      by simp,map_smul,smul_eq_mul]

/-- Within-domain Bondi radial jets of a scalar and its exact pullback
agree. The regularity assumption is imposed in the native chart. -/
private theorem physicalOutgoingRadialJets
    {S D : Set (ℝ × ℝ)} {J : Set ℝ} {χ : ℝ → ℝ} {r f F : ℝ × ℝ → ℝ} {k : ℕ}
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hJ : MapsTo Prod.snd S J) (hχ : DifferentiableOn ℝ χ J)
    (hJac : ∀ x ∈ J, derivWithin χ J x ≠ 0)
    (hMap : MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) S D)
    (hr : ContDiffOn ℝ (k+1 : ℕ) r D) (hf : ContDiffOn ℝ k f D)
    (hSlope : ∀ p ∈ D, partialV D r p ≠ 0) (hF : EqOn F (paperChartField χ f) S) :
    ∀ j ≤ k, EqOn ((BdBondi.radial S (paperChartField χ r))^[j] F)
      (paperChartField χ ((BdBondi.radial D r)^[j] f)) S := by
  have hr' := physicalOutgoingPartials hS hJ hχ
    (hr.differentiableOn (by exact_mod_cast (Nat.succ_ne_zero k))) hMap
  intro j
  induction j with
  | zero => intro _; exact hF
  | succ j ih =>
    intro hj p hp
    have hReg : ContDiffOn ℝ (1 : ℕ) ((BdBondi.radial D r)^[j] f) D :=
      iterated_radial_operator_contDiffOn hD hSlope j 1
        (hr.of_le (by exact_mod_cast (by omega : 1+j+1 ≤ k+1)))
        (hf.of_le (by exact_mod_cast (by omega : 1+j ≤ k)))
    have hPart := (physicalOutgoingPartials hS hJ hχ
      (hReg.differentiableOn (by norm_num)) hMap p hp).2
    simp only [Function.iterate_succ_apply',BdBondi.radial,paperChartField] at ⊢
    rw [Calc.partialV_congr (ih (by omega)) hp,hPart,(hr' p hp).2]
    exact mul_div_mul_left _ _ (hJac _ (hJ hp))

/-- Graph node P:main-noncollapsing-proposition (L.2399–2402,
Propositions 6.3–6.6). A differentiable outgoing chart with nonzero
Jacobian preserves all radial jets through order three of the two
Bondi lapse fields and the scalar, and through order two of the
incoming scalar derivative. This applies to finite charts at their
closed endpoints. -/
theorem mainNoncollapsingProposition_bondiJets_inOutgoingChart
    {Λ : ℝ} {S D : Set (ℝ × ℝ)} {J : Set ℝ} {χ : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hJ : MapsTo Prod.snd S J)
    (hχ : DifferentiableOn ℝ χ J) (hJac : ∀ x ∈ J, derivWithin χ J x ≠ 0)
    (hMap : MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) S D)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSlope : ∀ p ∈ D, 0 < partialV D r p) :
    let P := fun p : ℝ × ℝ => (p.1,χ p.2)
    let r' := paperChartField χ r
    let φ' := paperChartField χ φ
    let Ω' := paperChartLapse J χ Ω
    let R := BdBondi.radial D r
    let R' := BdBondi.radial S r'
    ∀ p ∈ S,
      (∀ j ≤ 3,
        (R'^[j] (bondiGamma S Ω' r')) p = (R^[j] (bondiGamma D Ω r)) (P p) ∧
        (R'^[j] (bondiGammabar S r')) p = (R^[j] (bondiGammabar D r)) (P p) ∧
        (R'^[j] φ') p = (R^[j] φ) (P p)) ∧
      ∀ j ≤ 2, (R'^[j] (partialU S φ')) p = (R^[j] (partialU D φ)) (P p) := by
  intro P r' φ' Ω' R R'
  have hD := hSol.2.1
  have hr := hSol.2.2.2.1
  have hφ := hSol.2.2.2.2.1
  have hΩ := hSol.2.2.1
  have hSlope' : ∀ p ∈ D, partialV D r p ≠ 0 := fun p hp => (hSlope p hp).ne'
  have hR := physicalOutgoingPartials hS hJ hχ (hr.differentiableOn (by norm_num)) hMap
  have hP := physicalOutgoingPartials hS hJ hχ (hφ.differentiableOn (by norm_num)) hMap
  have hΓ : EqOn (bondiGamma S Ω' r') (paperChartField χ (bondiGamma D Ω r)) S := by
    intro p hp
    change Ω (P p) * derivWithin χ J p.2 / partialV S r' p =
      Ω (P p) / partialV D r (P p)
    rw [(hR p hp).2,mul_comm (Ω (P p)),mul_div_mul_left _ _ (hJac _ (hJ hp))]
  have hGbar : EqOn (bondiGammabar S r') (paperChartField χ (bondiGammabar D r)) S := by
    intro p hp
    change -2 * partialU S r' p = -2 * partialU D r (P p)
    rw [(hR p hp).1]
  have hGReg : ContDiffOn ℝ (3 : ℕ) (bondiGamma D Ω r) D :=
    hΩ.div (Calc.contDiffOn_partialV hD hr) hSlope'
  have hBReg : ContDiffOn ℝ (3 : ℕ) (bondiGammabar D r) D :=
    contDiffOn_const.mul (Calc.contDiffOn_partialU hD hr)
  have hNReg : ContDiffOn ℝ (2 : ℕ) (partialU D φ) D :=
    Calc.contDiffOn_partialU hD hφ
  have g := physicalOutgoingRadialJets hS hD hJ hχ hJac hMap hr hGReg hSlope' hΓ
  have gb := physicalOutgoingRadialJets hS hD hJ hχ hJac hMap hr hBReg hSlope' hGbar
  have ph := physicalOutgoingRadialJets (F := φ') hS hD hJ hχ hJac hMap hr hφ hSlope'
    (fun _ _ => rfl)
  have dp := physicalOutgoingRadialJets hS hD hJ hχ hJac hMap (hr.of_le (by norm_num))
    hNReg hSlope' (fun p hp => (hP p hp).1)
  exact fun p hp => ⟨fun j hj => ⟨g j hj hp,gb j hj hp,ph j hj hp⟩,fun j hj => dp j hj hp⟩

/-- Graph node P:main-noncollapsing-proposition (L.2399–2402).
The positive radius derivatives on the lower and upper charts of the
covered mixed development give one C4 Bondi chart on the entire
development. The upper chart reaches the full outgoing endpoint and
uses the same within-domain Bondi jets through the closed interfaces. -/
theorem mainNoncollapsingProposition_bondiChartOnFullWidth
    {a t cut X lo hi Λ : ℝ} {χ χi : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hat : a < t) (htcut : t < cut) (hwidth : lo < hi)
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc lo hi) (Icc cut X))
    (hlo : χ lo = cut) (hhi : χ hi = X)
    (hSol : IsDoubleNullSolution 3 Λ (kM a t X) Ω r φ)
    (hLower : ∀ p ∈ kM a t cut, 0 < partialV (kM a t cut) r p)
    (hUpper : ∀ p ∈ kR a t lo hi,
      0 < partialV (kR a t lo hi) (paperChartField χ r) p) :
    let D := kM a t X
    let Q := kR a t lo hi
    let P := fun p : ℝ × ℝ => (p.1,χ p.2)
    let B := bondiMap r
    let Bi := invFunOn B D
    let r' := paperChartField χ r
    let φ' := paperChartField χ φ
    let Ω' := paperChartLapse (Icc lo hi) χ Ω
    let R := BdBondi.radial D r
    let R' := BdBondi.radial Q r'
    D = kM a t cut ∪ P '' Q ∧
    (∀ p ∈ D, 0 < partialV D r p) ∧
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ 4 B D ∧ ContDiffOn ℝ 4 Bi (B '' D) ∧
    ContDiffOn ℝ 3 (φ ∘ Bi) (B '' D) ∧
    ∀ p ∈ Q, bondiMap r' p = B (P p) ∧
      (∀ j ≤ 3,
        (R'^[j] (bondiGamma Q Ω' r')) p = (R^[j] (bondiGamma D Ω r)) (P p) ∧
        (R'^[j] (bondiGammabar Q r')) p = (R^[j] (bondiGammabar D r)) (P p) ∧
        (R'^[j] φ') p = (R^[j] φ) (P p)) ∧
      ∀ j ≤ 2, (R'^[j] (partialU Q φ')) p = (R^[j] (partialU D φ)) (P p) := by
  intro D Q P B Bi r' φ' Ω' R R'
  have hcutX : cut < X := by
    rw [← hlo,← hhi]
    exact hχ.strictMonoOn ⟨le_rfl,hwidth.le⟩ ⟨hwidth.le,le_rfl⟩ hwidth
  have hP : MapsTo P Q D := by
    intro p hp
    have hpχ := hχ.mapsTo hp.2
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans (htcut.le.trans hpχ.1),hpχ.2⟩
  have hLowerD : kM a t cut ⊆ D := fun _ hp =>
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hcutX.le⟩
  have hCover : D = kM a t cut ∪ P '' Q := by
    apply Subset.antisymm ?_ (union_subset hLowerD (image_subset_iff.mpr hP))
    intro p hp
    rcases le_total p.2 cut with h | h
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    · have hpχ : p.2 ∈ Icc cut X := ⟨h,hp.2.2.2⟩
      exact Or.inr ⟨(p.1,χi p.2),⟨⟨hp.1,hp.2.1⟩,hχ.mapsTo_inv hpχ⟩,
        Prod.ext rfl (hχ.rightInvOn hpχ)⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hat).prod (uniqueDiffOn_Icc hwidth)
  have hJ : MapsTo Prod.snd Q (Icc lo hi) := fun _ hp => hp.2
  have hχDiff := hχ.contDiffOn.differentiableOn (by norm_num)
  have hJac (v : ℝ) (hv : v ∈ Icc lo hi) := hχ.derivWithin_pos (by norm_num) hv
  have hr := hSol.2.2.2.1
  have hrDiff := hr.differentiableOn (by norm_num)
  have hrP := physicalOutgoingPartials hQ hJ hχDiff hrDiff hP
  have hSlope : ∀ p ∈ D, 0 < partialV D r p := by
    intro p hp
    rcases (hCover ▸ hp) with hp' | ⟨q,hq,rfl⟩
    · have he := Model2.partialV_subset hLowerD (gtContU_uniqueDiff_kM hat htcut) hp'
        (hrDiff p hp)
      rw [← he]
      exact hLower p hp'
    · have hpos := hUpper q hq
      rw [(hrP q hq).2] at hpos
      exact pos_of_mul_pos_right hpos (hJac _ hq.2).le
  have hSections (u : ℝ) : ({v : ℝ | (u,v) ∈ D}).OrdConnected := by
    by_cases hu : u ∈ Icc a t
    · have hSection : {v : ℝ | (u,v) ∈ D} = Icc u X := by
        ext v
        change a ≤ u ∧ u ≤ t ∧ u ≤ v ∧ v ≤ X ↔ u ≤ v ∧ v ≤ X
        simp only [hu.1,hu.2,true_and]
      rw [hSection]
      exact ordConnected_Icc
    · have hEmpty : {v : ℝ | (u,v) ∈ D} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun _ hv => hu ⟨hv.1,hv.2.1⟩
      rw [hEmpty]
      exact ordConnected_empty
  obtain ⟨hBij,hLeft,hRight,hB,hBi⟩ :=
    Gt36P.Chart.gt36_compact_chart (k := 3) hSol.2.1 (isCompact_kM a t X) hSections hr hSlope
  have hφ := hSol.2.2.2.2.1.comp (hBi.of_le (by norm_num)) hBij.surjOn.mapsTo_invFunOn
  have hJets := mainNoncollapsingProposition_bondiJets_inOutgoingChart
    hQ hJ hχDiff (fun v hv => (hJac v hv).ne') hP hSol hSlope
  exact ⟨hCover,hSlope,hBij,hLeft,hRight,hB,hBi,hφ,fun p hp => ⟨rfl,hJets p hp⟩⟩

end CriticalCollapse.NonColl
