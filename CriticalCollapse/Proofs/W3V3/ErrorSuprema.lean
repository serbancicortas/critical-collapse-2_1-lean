module

public import CriticalCollapse.Proofs.W3V3.ErrorEquation
public import CriticalCollapse.Proofs.W3V3.Supremum

@[expose] public section

namespace CriticalCollapse.W3V3

open Set MeasureTheory intervalIntegral Filter Topology

/-- Parameters in K′ for which the difference quotient is defined inside K,
including the one-sided convention at v=2R. -/
def admissibleParameters (lo hi v₁ h₀ h : ℝ) : Set ℝ :=
  (Icc lo hi ∩ Icc (v₁-h₀/2) (v₁+h₀/2)) ∩ Icc (lo-h) (hi-h)

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the admissible parameter set is compact. -/
theorem isCompact_admissibleParameters (lo hi v₁ h₀ h : ℝ) :
    IsCompact (admissibleParameters lo hi v₁ h₀ h) :=
  (isCompact_Icc.inter_right isClosed_Icc).inter_right isClosed_Icc

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
admissible parameters and their shifted values lie in the closed box. -/
theorem admissibleParameters_mem {lo hi v₁ h₀ h v : ℝ}
    (hv : v ∈ admissibleParameters lo hi v₁ h₀ h) :
    v ∈ Icc lo hi ∧ v+h ∈ Icc lo hi := by
  refine ⟨hv.1.1, ?_⟩
  constructor <;> linarith [hv.2.1, hv.2.2]

/-- Datum error from the first supremum in εₕ,. -/
noncomputable def datumError {U lo hi : ℝ} (B : VolterraBox U lo hi) (h v : ℝ) : ℝ :=
  |scalarDifferenceQuotient B.z0 h v-derivWithin B.z0 (Icc lo hi) v|

/-- The source's εₕ: supremum of the datum error plus U times the supremum
of the residual majorant over K′, with only admissible steps retained at the top
boundary,. The inserted zero fixes empty step sets. -/
noncomputable def sourceEpsilon {U lo hi : ℝ} (B : VolterraBox U lo hi)
    (W : ℝ × ℝ → ℝ) (v₁ h₀ h : ℝ) : ℝ :=
  nonnegativeSup (admissibleParameters lo hi v₁ h₀ h) (datumError B h) +
    U * nonnegativeSup (Icc 0 U ×ˢ admissibleParameters lo hi v₁ h₀ h)
      (residualMajorant B W h)

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the datum error is continuous on the closed admissible set. -/
theorem continuousOn_datumError {U lo hi : ℝ} (B : VolterraBox U lo hi)
    (v₁ h₀ h : ℝ) :
    ContinuousOn (datumError B h) (admissibleParameters lo hi v₁ h₀ h) := by
  have hd := B.z0_reg.continuousOn_derivWithin (uniqueDiffOn_Icc B.v_bounds) le_rfl
  have hz := B.z0_reg.continuousOn
  have hzshift : ContinuousOn (fun v => B.z0 (v+h))
      (admissibleParameters lo hi v₁ h₀ h) :=
    hz.comp (continuous_id.add_const h).continuousOn
      (fun _ hv => (admissibleParameters_mem hv).2)
  have hq : ContinuousOn (fun v => scalarDifferenceQuotient B.z0 h v)
      (admissibleParameters lo hi v₁ h₀ h) :=
    (hzshift.sub (hz.mono (fun _ hv => (admissibleParameters_mem hv).1))).div_const h
  exact (hq.sub (hd.mono (fun _ hv => (admissibleParameters_mem hv).1))).abs

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the residual majorant is continuous on the compact admissible box. -/
theorem continuousOn_residualMajorant {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi)) (v₁ h₀ h : ℝ) :
    ContinuousOn (residualMajorant B W h)
      (Icc 0 U ×ˢ admissibleParameters lo hi v₁ h₀ h) := by
  let K := Icc 0 U ×ˢ admissibleParameters lo hi v₁ h₀ h
  have hsub : K ⊆ Icc 0 U ×ˢ Icc lo hi := fun _ hp =>
    ⟨hp.1,(admissibleParameters_mem hp.2).1⟩
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1,p.2+h)) K
      (Icc 0 U ×ˢ Icc lo hi) := fun _ hp =>
    ⟨hp.1,(admissibleParameters_mem hp.2).2⟩
  have hshift : Continuous (fun p : ℝ × ℝ => (p.1,p.2+h)) := by fun_prop
  have ha := B.a_reg.continuousOn.mono hsub
  have hA := B.a_reg.continuousOn.comp hshift.continuousOn hm
  have hs := B.S_reg.continuousOn.mono hsub
  have hS := B.S_reg.continuousOn.comp hshift.continuousOn hm
  have hK := (uniqueDiffOn_Icc B.u₁_positive).prod (uniqueDiffOn_Icc B.v_bounds)
  have hav := (DoubleNull.contDiffOn_partialV (n := 0)
    (B.a_reg.of_le (by norm_num)) hK).continuousOn.mono hsub
  have hsv := (DoubleNull.contDiffOn_partialV (n := 0)
    B.S_reg hK).continuousOn.mono hsub
  exact (((hA.sub ha).abs.mul (hW.mono hsub).abs).add
    ((((hA.sub ha).div_const h).sub hav).abs.mul (B.Z_cont.mono hsub).abs)).add
      (((hS.sub hs).div_const h).sub hsv).abs

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the two source suprema have bounded carriers, so their real suprema apply. -/
theorem sourceEpsilon_bddAbove {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi)) (v₁ h₀ h : ℝ) :
    BddAbove (insert 0 (datumError B h '' admissibleParameters lo hi v₁ h₀ h)) ∧
    BddAbove (insert 0 (residualMajorant B W h ''
      (Icc 0 U ×ˢ admissibleParameters lo hi v₁ h₀ h))) := by
  exact ⟨bddAbove_insert_image (isCompact_admissibleParameters lo hi v₁ h₀ h)
      (continuousOn_datumError B v₁ h₀ h),
    bddAbove_insert_image (isCompact_Icc.prod (isCompact_admissibleParameters lo hi v₁ h₀ h))
      (continuousOn_residualMajorant B hW v₁ h₀ h)⟩

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the source error scale is nonnegative. -/
theorem sourceEpsilon_nonneg {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi)) (v₁ h₀ h : ℝ) :
    0 ≤ sourceEpsilon B W v₁ h₀ h := by
  obtain ⟨hd,hr⟩ := sourceEpsilon_bddAbove B hW v₁ h₀ h
  exact add_nonneg (nonnegativeSup_nonneg hd)
    (mul_nonneg B.u₁_positive.le (nonnegativeSup_nonneg hr))

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the exact two-supremum error scale tends to zero for admissible nonzero steps. -/
theorem sourceEpsilon_tendsto_zero {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi)) (v₁ h₀ : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ h, h ≠ 0 → |h| < δ → sourceEpsilon B W v₁ h₀ h < ε := by
  intro ε hε
  have hU : 0 < U := B.u₁_positive
  obtain ⟨δ,hδ,hsmall⟩ := volterraErrorMajorant_tendsto_zero B hW (ε/4) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro h hh hhd
  have hd : ∀ v ∈ admissibleParameters lo hi v₁ h₀ h, datumError B h v ≤ ε/4 := by
    intro v hv
    obtain ⟨hv₀,hvh⟩ := admissibleParameters_mem hv
    have hm := hsmall h hh hhd 0 ⟨le_rfl,B.u₁_positive.le⟩ v hv₀ hvh
    rw [volterraErrorMajorant_eq] at hm
    have hr := residualMajorant_nonneg B W h (0,v)
    have hu := B.u₁_positive
    dsimp [datumError]
    nlinarith
  have hr : ∀ p ∈ Icc 0 U ×ˢ admissibleParameters lo hi v₁ h₀ h,
      residualMajorant B W h p ≤ (ε/4)/U := by
    intro p hp
    obtain ⟨hv,hvh⟩ := admissibleParameters_mem hp.2
    have hm := hsmall h hh hhd p.1 hp.1 p.2 hv hvh
    rw [volterraErrorMajorant_eq] at hm
    apply (le_div_iff₀ B.u₁_positive).2
    have hn := abs_nonneg (scalarDifferenceQuotient B.z0 h p.2-
      derivWithin B.z0 (Icc lo hi) p.2)
    nlinarith
  have hds := nonnegativeSup_le (by positivity : (0:ℝ) ≤ ε/4) hd
  have hrs := nonnegativeSup_le (by positivity : (0:ℝ) ≤ (ε/4)/U) hr
  have hmul := mul_le_mul_of_nonneg_left hrs B.u₁_positive.le
  have hu : U ≠ 0 := ne_of_gt B.u₁_positive
  have hcancel : U*((ε/4)/U) = ε/4 := by field_simp
  unfold sourceEpsilon
  rw [hcancel] at hmul
  linarith

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
subtraction and Gronwall give the source bound with its exact εₕ. -/
theorem sourceEpsilon_error_bound {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : satisfiesDifferenceQuotientLimitEquation B W)
    {M : ℝ} (hM : 0 ≤ M) (hMa : ∀ p ∈ Icc 0 U ×ˢ Icc lo hi, |B.a p| ≤ M)
    (v₁ h₀ : ℝ) {h : ℝ} (hh : h ≠ 0) {v : ℝ}
    (hv : v ∈ admissibleParameters lo hi v₁ h₀ h) :
    (∀ u ∈ Icc 0 U, |differenceQuotientError B.Z W h (u,v)| ≤
      sourceEpsilon B W v₁ h₀ h + M*∫ s in 0..u, |differenceQuotientError B.Z W h (s,v)|) ∧
    ∀ u ∈ Icc 0 U, |differenceQuotientError B.Z W h (u,v)| ≤
      sourceEpsilon B W v₁ h₀ h * Real.exp (M*U) := by
  obtain ⟨hd,hr⟩ := sourceEpsilon_bddAbove B hW.1 v₁ h₀ h
  obtain ⟨hv₀,hvh⟩ := admissibleParameters_mem hv
  exact differenceQuotient_error_estimate B hW hh hv₀ hvh hM
    (nonnegativeSup_nonneg hd) (nonnegativeSup_nonneg hr)
    (fun s hs => hMa (s,v+h) ⟨hs,hvh⟩)
    (le_nonnegativeSup hd hv)
    (fun s hs => le_nonnegativeSup hr ⟨hs,hv⟩)

end CriticalCollapse.W3V3
