module

public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.B0ChainA.NegativeChart
public import CriticalCollapse.Proofs.BnChainA.JacobianChart
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.CovRootA.Jets
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.Prio14.LocalPasting
public import CriticalCollapse.Proofs.Reg41b.Geometry
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCenterData
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology B0 B0x287 Elem

set_option autoImplicit false

/-- The full background chart in gives the solution on
`b0P` required by the audited regional interfaces. Its fields agree with
the supplied triple on the original chart and pull back to the paper triple
on the whole negative domain. -/
theorem mainNoncollapsing_fullBackground (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > (0 : ℝ), ∀ Cbg : ℝ,
      ∀ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n (b0c n) Λ uIn V₀ Cbg Ω r φ ΩV rV φV →
      let P := regionIIV n (b0c n) Λ uIn ∪ regionExt uIn V₀
      let ΩFull : ℝ × ℝ → ℝ := fun p =>
        if p.2 < 0 then 2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) *
          Ω (p.1, -|p.2| ^ (2 * (n : ℝ))) else ΩV p
      let rFull : ℝ × ℝ → ℝ := fun p =>
        if p.2 < 0 then r (p.1, -|p.2| ^ (2 * (n : ℝ))) else rV p
      let φFull : ℝ × ℝ → ℝ := fun p =>
        if p.2 < 0 then φ (p.1, -|p.2| ^ (2 * (n : ℝ))) else φV p
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) ΩFull rFull φFull ∧
      (EqOn ΩFull ΩV P ∧ EqOn rFull rV P ∧ EqOn φFull φV P) ∧
      (EqOn (paperLapse n ΩFull) Ω (b0D uIn) ∧
        EqOn (rFull ∘ toUV n) r (b0D uIn) ∧ EqOn (φFull ∘ toUV n) φ (b0D uIn)) := by
  obtain ⟨U, hU, hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  refine ⟨U, hU, ?_⟩
  intro uIn hu V₀ hV₀ Cbg Ω r φ ΩV rV φV hBg
  dsimp only
  let P := regionIIV n (b0c n) Λ uIn ∪ regionExt uIn V₀
  let E := toUV n '' b0D uIn
  let ΩNeg : ℝ × ℝ → ℝ := fun q =>
    2*(n : ℝ)*|q.2|^(2*(n : ℝ)-1)*Ω (q.1,b0vOfV n q.2)
  let rNeg : ℝ × ℝ → ℝ := fun q => r (q.1,b0vOfV n q.2)
  let φNeg : ℝ × ℝ → ℝ := fun q => φ (q.1,b0vOfV n q.2)
  have hDomain' : regionI (b0c n) Λ uIn ∪ regionII (b0c n) Λ uIn = b0D uIn :=
    hDomain (b0c n) (b0c_sq_eq n hn) uIn hu
  have hPaper := hBg.1 3 (by decide)
  rw [hDomain'] at hPaper
  obtain ⟨hNeg, hPullback, _⟩ := B0ChainA.negativeChart_transport hn hu.2 hPaper
  have hSupplied : IsDoubleNullSolution 3 Λ P ΩV rV φV := hBg.2.2.2.1
  have hE : E = {p : ℝ × ℝ |
      uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 < 0} :=
    toUV_image_b0D (by omega : 1 ≤ n) uIn
  have hII := B0ChainA.hyp51_frozen_chart hn Λ uIn
  have hUnion : E ∪ P = b0P n uIn V₀ := by
    ext p
    rw [mem_union, hE]
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.le.trans hV₀.le⟩
      · rcases hp with hp | hp
        · obtain ⟨q, hq, rfl⟩ := hp
          have hqD : q ∈ b0D uIn := hDomain' ▸ Or.inr hq
          have hqU := hqD.2.1.trans_lt hqD.2.2
          exact ⟨hqD.1, hqU,
            (b0Vchart_le_iff (by omega : 1 ≤ n) hqU hqD.2.2).2 hqD.2.1,
            (b0Vchart_neg hqD.2.2).le.trans hV₀.le⟩
        · exact ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
    · intro hp
      rcases lt_or_ge p.2 0 with hneg | hnonneg
      · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2.1, hneg⟩
      · exact Or.inr (Or.inr ⟨hp.1, hp.2.1, hnonneg, hp.2.2.2⟩)
  have hCover : ∀ p ∈ E ∪ P,
      (p ∈ E ∧ E ∈ 𝓝[E ∪ P] p) ∨ (p ∈ P ∧ P ∈ 𝓝[E ∪ P] p) := by
    rw [hUnion]
    intro p hp
    rcases lt_or_ge p.2 0 with hneg | hnonneg
    · refine Or.inl ⟨hE.symm ▸ ⟨hp.1, hp.2.1, hp.2.2.1, hneg⟩, ?_⟩
      have hNear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < 0 :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds hneg
      filter_upwards [self_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds] with q hq hqneg
      exact hE.symm ▸ ⟨hq.1, hq.2.1, hq.2.2.1, hqneg⟩
    · refine Or.inr ⟨Or.inr ⟨hp.1, hp.2.1, hnonneg, hp.2.2.2⟩, ?_⟩
      have hgap : b0VC n Λ p.1 < p.2 :=
        (b0Vchart_neg (b0vC_neg n hΛ hp.2.1)).trans_le hnonneg
      have hNear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, b0VC n Λ q.1 < q.2 :=
        (isOpen_lt ((b0VC_continuous n Λ).comp continuous_fst) continuous_snd).mem_nhds hgap
      filter_upwards [self_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds] with q hq hqgap
      rcases lt_or_ge q.2 0 with hqneg | hqnonneg
      · exact Or.inl (hII.1 ▸ (B0.reg41_region_iff (by omega : 1 ≤ n) hΛ).2
          ⟨hq.1, hq.2.1, hqgap.le, hqneg⟩)
      · exact Or.inr ⟨hq.1, hq.2.1, hqnonneg, hq.2.2.2⟩
  have hMatch : ∀ p ∈ P, p.2 < 0 → ΩNeg p = ΩV p ∧ rNeg p = rV p ∧ φNeg p = φV p := by
    rintro p (⟨q, hq, rfl⟩ | hp) hneg
    · obtain ⟨hr, hφ, hΩ⟩ := hBg.2.2.2.2.1 q hq
      have hInverse := b0vOfV_b0Vchart hn hq.2.2.2
      change ΩNeg (toUV n q) = _ ∧ rNeg (toUV n q) = _ ∧ φNeg (toUV n q) = _
      simpa only [ΩNeg, rNeg, φNeg, toUV, hInverse] using ⟨hΩ.symm, hr.symm, hφ.symm⟩
    · exact (hneg.not_ge hp.2.2.1).elim
  have hFields {fNeg fV : ℝ × ℝ → ℝ} (h : ∀ p ∈ P, p.2 < 0 → fNeg p = fV p) :
      EqOn (fun p => if p.2 < 0 then fNeg p else fV p) fV P :=
    fun p hp => by by_cases hneg : p.2 < 0 <;> simp [hneg, h p hp]
  have hMatchOn : EqOn ΩNeg ΩV (E ∩ P) ∧ EqOn rNeg rV (E ∩ P) ∧
      EqOn φNeg φV (E ∩ P) :=
    ⟨fun p hp => (hMatch p hp.2 (hE ▸ hp.1).2.2.2).1,
      fun p hp => (hMatch p hp.2 (hE ▸ hp.1).2.2.2).2.1,
      fun p hp => (hMatch p hp.2 (hE ▸ hp.1).2.2.2).2.2⟩
  obtain ⟨ΩG, rG, φG, hG, hGN, hGV⟩ :=
    Prio14.solution_union_of_local_cover hNeg hSupplied hCover hMatchOn
  have hFullOnE (fNeg fV : ℝ × ℝ → ℝ) :
      EqOn (fun p => if p.2 < 0 then fNeg p else fV p) fNeg E :=
    fun p hp => ite_eq_left (hE ▸ hp).2.2.2
  have hFullOnP := And.intro (hFields (fun p hp hh => (hMatch p hp hh).1))
    (And.intro (hFields (fun p hp hh => (hMatch p hp hh).2.1))
      (hFields (fun p hp hh => (hMatch p hp hh).2.2)))
  refine ⟨?_, hFullOnP, ?_⟩
  · rw [← hUnion]
    exact GarfProv.solution_congr
      (((hFullOnE ΩNeg ΩV).trans hGN.1.symm).union (hFullOnP.1.trans hGV.1.symm))
      (((hFullOnE rNeg rV).trans hGN.2.1.symm).union (hFullOnP.2.1.trans hGV.2.1.symm))
      (((hFullOnE φNeg φV).trans hGN.2.2.symm).union (hFullOnP.2.2.trans hGV.2.2.symm)) hG
  · have hAt (p : ℝ × ℝ) (hp : p ∈ b0D uIn) : toUV n p ∈ E := ⟨p, hp, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      unfold paperLapse
      change (if (toUV n p).2 < 0 then ΩNeg (toUV n p) else ΩV (toUV n p)) /
        (2 * (n : ℝ) * |b0Vchart n p.2| ^ (2 * (n : ℝ) - 1)) = Ω p
      have hneg : (toUV n p).2 < 0 := b0Vchart_neg hp.2.2
      rw [ite_eq_left hneg]
      exact (hPullback p hp).1
    · intro p hp
      exact (hFullOnE rNeg rV (hAt p hp)).trans (hPullback p hp).2.1
    · intro p hp
      exact (hFullOnE φNeg φV (hAt p hp)).trans (hPullback p hp).2.2

/-- The two field agreements from the full chart transfer the original
background predicate to the single triple used by the regional interfaces. -/
theorem mainNoncollapsing_fullBackgroundPredicate {n : ℕ} {Λ a V₀ Cbg : ℝ}
    (hΛ : Λ < 0)
    {Ω r φ ΩV rV φV ΩFull rFull φFull : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV)
    (hDomain : regionI (b0c n) Λ a ∪ regionII (b0c n) Λ a = b0D a)
    (hV : let P := regionIIV n (b0c n) Λ a ∪ regionExt a V₀
      EqOn ΩFull ΩV P ∧ EqOn rFull rV P ∧ EqOn φFull φV P)
    (hPaper : EqOn (paperLapse n ΩFull) Ω (b0D a) ∧
      EqOn (rFull ∘ toUV n) r (b0D a) ∧ EqOn (φFull ∘ toUV n) φ (b0D a)) :
    IsSection3to5Background n (b0c n) Λ a V₀ Cbg
      (paperLapse n ΩFull) (rFull ∘ toUV n) (φFull ∘ toUV n) ΩFull rFull φFull := by
  let c := b0c n
  let D := regionI c Λ a ∪ regionII c Λ a
  let P := regionIIV n c Λ a ∪ regionExt a V₀
  have hDPaper : D = b0D a := hDomain
  obtain ⟨eΩ, er, eφ⟩ := hDPaper.symm ▸ hPaper
  obtain ⟨eΩV, erV, eφV⟩ := hV
  have eU {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (e : EqOn f g S) :
      EqOn (partialU S f) (partialU S g) S := fun _ hp => DoubleNull.partialU_congr e hp
  have eV {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (e : EqOn f g S) :
      EqOn (partialV S f) (partialV S g) S := fun _ hp => DoubleNull.partialV_congr e hp
  have eLog : EqOn (fun p => Real.log (ΩFull p)) (fun p => Real.log (ΩV p)) P :=
    fun p hp => congrArg Real.log (eΩV hp)
  dsimp only [D, P, c, regionExt] at eΩ er eφ eΩV erV eφV eLog
  obtain ⟨hSol, hCenter, hCurve, hVSol, hCharts, hPos, hVPos, hExt⟩ := hBg
  refine ⟨fun k hk => GarfProv.solution_congr eΩ er eφ (hSol k hk),
    RiiOwnerA.riiBc_centerData_congr eΩ er eφ hCenter, ?_,
    GarfProv.solution_congr eΩV erV eφV hVSol, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpD : p ∈ D := Or.inr (by
      obtain ⟨hu, hu₀, hv⟩ := hp
      refine ⟨hu, hu₀, hv.ge, ?_⟩
      rw [hv]
      exact neg_lt_zero.mpr (mul_pos
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _))
        (Real.rpow_pos_of_pos (abs_pos.mpr hu₀.ne) _)))
    simpa only [eΩ hpD, er hpD, eφ hpD, eU er hpD, eV er hpD, eU eφ hpD, eV eφ hpD]
      using hCurve p hp
  · intro p hp
    have hpD : p ∈ D := Or.inr hp
    have hpP : (p.1, coordV n p.2) ∈ P := Or.inl ⟨p, hp, rfl⟩
    simpa only [eΩ hpD, er hpD, eφ hpD, eΩV hpP, erV hpP, eφV hpP] using hCharts p hp
  · intro p hp
    simpa only [eV er hp] using hPos p hp
  · intro p hp
    simpa only [erV hp, eV erV hp] using hVPos p hp
  · intro p hp
    have hpP : p ∈ P := Or.inr hp
    simpa only [eΩV hpP, erV hpP, eφV hpP, eU erV hpP, eU eφV hpP, eU eΩV hpP,
      eV erV hpP, eV (eV erV) hpP, eV (eV (eV erV)) hpP, eV (eV (eV (eV erV))) hpP,
      eV eφV hpP, eV (eV eφV) hpP, eV (eV (eV eφV)) hpP,
      eV eLog hpP, eV (eV eLog) hpP, eV (eV (eV eLog)) hpP,
      eU (eV erV) hpP, eV (eU (eV erV)) hpP, eV (eV (eU (eV erV))) hpP,
      eV (eV (eV (eU (eV erV)))) hpP,
      eU (eV eφV) hpP, eV (eU (eV eφV)) hpP, eV (eV (eU (eV eφV))) hpP,
      eU (eV eLog) hpP, eV (eU (eV eLog)) hpP, eV (eV (eU (eV eLog))) hpP] using hExt p hp

/-- The amended chart agrees with the strip-two chart and, on the exterior
interval, with the integral coordinate used by the exterior interface. -/
theorem mainNoncollapsing_fullChart {n : ℕ} {Λ uIn V₀ ε : ℝ}
    (hV₀ : 0 < V₀) (ht : uEpsVal ε ∈ Ico uIn 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ) :
    let PFull := {p : ℝ × ℝ |
      uIn ≤ p.1 ∧ p.1 < 0 ∧ coordV n p.1 ≤ p.2 ∧ p.2 ≤ V₀}
    let t := uEpsVal ε
    let c := b0c n
    tildeVMap PFull c t ε Ω r =
      Rrx294.tildeV ε (c ^ 2) |t| (fun V => Gt36.bondiGamma (b0P n uIn V₀) Ω r (t, V)) ∧
    EqOn (tildeVMap PFull c t ε Ω r) (BnChainA.bnTildeV n uIn V₀ Ω r ε) (Icc 0 V₀) := by
  refine ⟨rfl, ?_⟩
  intro V hV
  unfold tildeVMap BnChainA.bnTildeV
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hV.1]
  intro W hW
  have hExt : regionExt uIn V₀ ⊆ b0P n uIn V₀ := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hDiff : UniqueDiffOn ℝ (regionExt uIn V₀) := CovRootA.uniqueDiffOn_regionExt hV₀
  have hPoint : (uEpsVal ε, W) ∈ regionExt uIn V₀ :=
    ⟨ht.1, ht.2, hW.1, hW.2.trans hV.2⟩
  have hSlope := Model2.partialV_subset hExt hDiff hPoint
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hExt hPoint))
  unfold BnChainA.bnTildeJacobian
  change (2 * |uEpsVal ε| ^ (b0c n ^ 2) /
      (Ω (uEpsVal ε, W) / partialV (b0P n uIn V₀) r (uEpsVal ε, W))) ^ (ε * (2 - ε)) =
    (2 * |uEpsVal ε| ^ (b0c n ^ 2) /
      (Ω (uEpsVal ε, W) / partialV (regionExt uIn V₀) r (uEpsVal ε, W))) ^ (ε * (2 - ε))
  rw [hSlope]

end CriticalCollapse.Cond
