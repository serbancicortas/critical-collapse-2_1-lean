module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.IncomingFrozen
public import CriticalCollapse.Proofs.RrChainD.TerminalTraceConvergence

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull B0

/-- Integrate the scaled scalar difference first on the zero-label edge and then
on the fixed incoming cone. The constant is independent of the terminal cone. -/
theorem exteriorIncoming_pairedScalar {a b W α η ε CD CV : ℝ}
    {E D : Set (ℝ × ℝ)} {rT r φT φ : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (ha : -1 ≤ a) (hW : 0 < W) (he : 0 ≤ ε)
    (hCD : 0 ≤ CD) (hCV : 0 ≤ CV) (hη : η ≤ 2) (hGap : 0 < 2-α-η)
    (hrT : DifferentiableOn ℝ rT E) (hr : DifferentiableOn ℝ r D)
    (hφT : DifferentiableOn ℝ φT E) (hφ : DifferentiableOn ℝ φ D)
    (hQT : Icc a b ×ˢ Icc 0 W ⊆ E) (hQD : Icc a b ×ˢ Icc 0 W ⊆ D)
    (hrb : rT (b,0) = r (b,0)) (hφb : φT (b,0) = (1-ε)*φ (b,0))
    (hEdge : ∀ u ∈ Icc a b,
      |Gt36.bondiGammabar E rT (u,0) - Gt36.bondiGammabar D r (u,0)| ≤ CD*ε*|u|^(2-η) ∧
      |partialU E φT (u,0) - (1-ε)*partialU D φ (u,0)| ≤ CD*ε*|u|^(1-α-η))
    (hV : ∀ w ∈ Icc 0 W, |partialV E φT (a,w) - (1-ε)*partialV D φ (a,w)| ≤ CV*ε) :
    ∀ w ∈ Icc 0 W, |φT (a,w) - (1-ε)*φ (a,w)| ≤ (CD/(2-α-η) + CV*W)*ε := by
  have h0 : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl,hW.le⟩
  have hA : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hZero := (RrChainD.strip2_terminalRadiusScalarShifts hab hb ha he hCD hη hGap
    hrT hr hφT hφ (fun _ hu => hQT ⟨hu,h0⟩) (fun _ hu => hQD ⟨hu,h0⟩) hrb hφb
    (fun u hu => (hEdge u hu).1) (fun u hu => (hEdge u hu).2)).2
  let G := fun w => φT (a,w) - (1-ε)*φ (a,w)
  have hDer (v : ℝ) (hv : v ∈ Icc 0 W) : HasDerivWithinAt G
      (partialV E φT (a,v) - (1-ε)*partialV D φ (a,v)) (Icc 0 W) v :=
    (GammaCe.trace_hasDerivWithinAt (fun _ hw => hQT ⟨hA,hw⟩)
      (hφT _ (hQT ⟨hA,hv⟩))).sub ((GammaCe.trace_hasDerivWithinAt
      (fun _ hw => hQD ⟨hA,hw⟩) (hφ _ (hQD ⟨hA,hv⟩))).const_mul _)
  intro w hw
  have h := (convex_Icc (0 : ℝ) W).norm_image_sub_le_of_norm_hasDerivWithin_le hDer
    (fun z hz => by simpa only [Real.norm_eq_abs] using hV z hz) h0 hw
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hw.1] at h
  calc
    |G w| ≤ |G w-G 0| + |G 0| := by simpa only [sub_add_cancel] using abs_add_le (G w-G 0) (G 0)
    _ ≤ CV*ε*W + CD*ε/(2-α-η) := add_le_add
      (h.trans (mul_le_mul_of_nonneg_left hw.2 (mul_nonneg hCV he))) hZero
    _ = _ := by ring

/-- The paired radius and scaled scalar jets on the retained exterior interval
give the last two clauses of Proposition 6.6. The background radial chart extends
down to the Region II seam, so a negative matching label is allowed. Both the
epsilon cutoff and the comparison constant are fixed before the perturbed fields. -/
theorem exteriorIncoming_equalRadius_fromExterior {n : ℕ} (hn : 1 ≤ n)
    {c Λ a V₀ W CR Cφ : ℝ} (ha : a < 0) (hL : coordV n (vCurve c Λ a) < 0)
    (hW : 0 < W) (hWV : W < V₀) (hCR : 0 < CR) (hCφ : 0 ≤ Cφ)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let D := regionIIV n c Λ a ∪ regionExt a V₀
    IsDoubleNullSolution 3 Λ D Ω r φ → (∀ p ∈ D, 0 < partialV D r p) →
    ∃ δ > 0, ∃ C_in > 0, ∀ ε ∈ Ioo (0 : ℝ) δ,
    ∀ (PT : Set (ℝ × ℝ)) (rT φT : ℝ × ℝ → ℝ),
    (∀ w ∈ Icc 0 W, |rT (a,w) - r (a,w)| ≤ CR*ε) →
    (∀ w ∈ Icc 0 W, ∀ j ≤ 2,
      |((BdBondi.radial PT rT)^[j] φT) (a,w) -
        (1-ε)*((BdBondi.radial D r)^[j] φ) (a,w)| ≤ Cφ*ε) →
    (∀ w ∈ Icc 0 W, ∃ v, (a,v) ∈ D ∧ rT (a,w) = r (a,v)) ∧
    ∀ w v, w ∈ Icc 0 W → (a,v) ∈ D → rT (a,w) = r (a,v) →
      |φT (a,w) - φ (a,v)| ≤ C_in*ε ∧
      |bondiDr1 PT rT φT (a,w) - bondiDr1 D r φ (a,v)| ≤ C_in*ε ∧
      |bondiDr2 PT rT φT (a,w) - bondiDr2 D r φ (a,v)| ≤ C_in*ε := by
  intro D hs hPos
  let L := coordV n (vCurve c Λ a)
  let I := Icc L V₀
  let R := fun v => r (a,v)
  let J := Icc (R L) (R V₀)
  let f := fun ρ => φ (a,Function.invFunOn R I ρ)
  have hLV : L < V₀ := hL.trans (hW.trans hWV)
  have hSlice (v : ℝ) : (a,v) ∈ D ↔ v ∈ I := by
    constructor
    · rintro (h | h)
      · obtain ⟨_,_,hv,h0⟩ := (SmallB151.regionIIV_iff hn c Λ a (a,v)).mp h
        exact ⟨hv,h0.le.trans (hW.trans hWV).le⟩
      · exact ⟨hL.le.trans h.2.2.1,h.2.2.2⟩
    · intro hv
      rcases lt_or_ge v 0 with h0 | h0
      · exact Or.inl ((SmallB151.regionIIV_iff hn c Λ a (a,v)).mpr ⟨le_rfl,ha,hv.1,h0⟩)
      · exact Or.inr ⟨le_rfl,ha,h0,hv.2⟩
  have hMap : MapsTo (fun v => (a,v)) I D := fun v => (hSlice v).mpr
  have hr := hs.2.2.2.1
  have hφ := hs.2.2.2.2.1
  have hR : ContDiffOn ℝ 4 R I := hr.comp (contDiffOn_const.prodMk contDiffOn_id) hMap
  have hSlope (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
    change 0 < derivWithin (fun z => r (a,z)) I v
    rw [(GammaCe.trace_hasDerivWithinAt hMap
      (hr.differentiableOn (by decide) _ (hMap hv))).derivWithin (uniqueDiffOn_Icc hLV v hv)]
    exact hPos _ (hMap hv)
  obtain ⟨hJ,hImage,hInv,_,_,hReg⟩ := P66ExtB.radialChart_interval hLV hR hSlope
  have hF : ContDiffOn ℝ 3 f J := (hφ.comp (contDiffOn_const.prodMk contDiffOn_id) hMap).comp
    (hReg.of_le (by norm_num)) hInv
  have hJet := exteriorBondi_profileJets (m := 3) hLV hr hMap (fun v hv => hPos _ (hMap hv)) hF
    (exteriorBondi_regularity hs.2.1 hr hPos hφ)
  have bounds (i : Fin 4) : ∃ M : ℝ, ∀ ρ ∈ J, |iteratedDerivWithin i.val f J ρ| ≤ M := by
    have hi : i.val ≤ 3 := by omega
    have hcont := hF.continuousOn_iteratedDerivWithin (m := i.val) (by exact_mod_cast hi)
      (uniqueDiffOn_Icc hJ)
    simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn hcont
  choose M hM using bounds
  let B := ∑ i : Fin 4, max 0 (M i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => le_max_left _ _
  have hBound (j : ℕ) (hj : j ≤ 3) (ρ : ℝ) (hρ : ρ ∈ J) :
      |iteratedDerivWithin j f J ρ| ≤ B := by
    let i : Fin 4 := ⟨j,by omega⟩
    exact (hM i ρ hρ).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun z _ => le_max_left (0 : ℝ) (M z)) (Finset.mem_univ i)))
  have hRJ {v} (hv : v ∈ I) : R v ∈ J := by
    change R v ∈ Icc (R L) (R V₀)
    rw [← hImage]
    exact mem_image_of_mem R hv
  obtain ⟨δ,hδ,hRet⟩ := exteriorFrozenRetainedCone_commonRadius hn ha hL hW hWV hCR hs hPos
  refine ⟨δ,hδ,1+Cφ+B+B*CR,by positivity,?_⟩
  intro ε hε PT rT φT hRadius hPaired
  refine ⟨fun w hw => (hRet ε hε rT hRadius w hw).exists,?_⟩
  intro w v hw hv heq
  have hw' : w ∈ I := ⟨hL.le.trans hw.1,hw.2.trans hWV.le⟩
  have hv' := (hSlice v).mp hv
  have row (j : ℕ) (hj : j ≤ 2) :
      |((BdBondi.radial PT rT)^[j] φT) (a,w) - ((BdBondi.radial D r)^[j] φ) (a,v)| ≤
        (1+Cφ+B+B*CR)*ε := by
    let g := iteratedDerivWithin j f J
    let y := ((BdBondi.radial PT rT)^[j] φT) (a,w)
    have eqw := hJet j (by omega) w hw'
    have eqv := hJet j (by omega) v hv'
    change g (R w) = _ at eqw
    change g (R v) = _ at eqv
    have hp : |y-(1-ε)*g (R w)| ≤ Cφ*ε := by rw [eqw]; exact hPaired w hw j hj
    have hRad : |R w-R v| ≤ CR*ε := by simpa only [R,← heq,abs_sub_comm] using hRadius w hw
    have hShift : |g (R w)-g (R v)| ≤ B*(CR*ε) :=
      (Rrx294.regionIIEpsilonPart2_backgroundShift hJ (hRJ hv') (hRJ hw') hF hBound hj).trans
        (mul_le_mul_of_nonneg_left hRad hB)
    have hScale : |(1-ε)*g (R w) - g (R w)| ≤ B*ε := by
      rw [show (1-ε)*g (R w) - g (R w) = -(g (R w)*ε) by ring,abs_neg,abs_mul,
        abs_of_pos hε.1]
      exact mul_le_mul_of_nonneg_right (hBound j (by omega) _ (hRJ hw')) hε.1.le
    change |y - _| ≤ _
    rw [← eqv]
    have hsum := (abs_sub_le y ((1-ε)*g (R w)) (g (R v))).trans
      (add_le_add hp ((abs_sub_le _ (g (R w)) _).trans (add_le_add hScale hShift)))
    linarith only [hsum,hε.1]
  exact ⟨row 0 (by decide),row 1 (by decide),row 2 (by decide)⟩

end CriticalCollapse.Cond
