module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundCone
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CorrectedStatement
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FullConeBackground
import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.BondiConv2.Formulas

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem FirstStripCorrected

set_option autoImplicit false

/-- The full incoming radius map is injective and its inverse gives the
prescribed scalar datum at every radius on that cone. -/
theorem firstStrip_backgroundIncomingInverse {n : ℕ}
    {Λ uIn V₀ : ℝ} (hu : uIn < 0)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hSolution : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hSlope : ∀ V ∈ Icc (b0VGamma n uIn) V₀,
      0 < partialV (b0P n uIn V₀) rb (uIn,V)) :
    let I := Icc (b0VGamma n uIn) V₀
    StrictMonoOn (fun V => rb (uIn,V)) I ∧
    ∀ V ∈ I, RiiEps.backgroundConeData n uIn V₀ rb φb (rb (uIn,V)) = φb (uIn,V) := by
  intro I
  have hMap : MapsTo (fun V => (uIn,V)) I (b0P n uIn V₀) :=
    fun _ hV => ⟨le_rfl,hu,hV.1,hV.2⟩
  have hr := hSolution.2.2.2.1
  have hDeriv (V : ℝ) (hV : V ∈ I) :
      HasDerivWithinAt (fun W => rb (uIn,W))
        (partialV (b0P n uIn V₀) rb (uIn,V)) I V :=
    B0.hasDerivWithinAt_vslice (hr.differentiableOn (by norm_num) _ (hMap hV)) hMap
  have hMono : StrictMonoOn (fun V => rb (uIn,V)) I :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (hr.continuousOn.comp (by fun_prop) hMap)
      (fun V hV => (hDeriv V (interior_subset hV)).mono interior_subset)
      (fun V hV => hSlope V (interior_subset hV))
  refine ⟨hMono, ?_⟩
  intro V hV
  have hDouble : StrictMonoOn (fun W => 2 * rb (uIn,W)) I :=
    fun _ hW _ hZ hWZ => mul_lt_mul_of_pos_left (hMono hW hZ hWZ) (by norm_num)
  exact congrArg (fun W => φb (uIn,W)) (hDouble.injOn.leftInvOn_invFunOn hV)

/-- The frozen Part 1 incoming-radius binder ranges over the physical
negative half-cone. Its image is half open at the seam radius. -/
theorem firstStrip_negativeIncomingRange {n : ℕ} (hn : 1 ≤ n)
    {uIn V₀ : ℝ} (hu : uIn < 0) (hV₀ : 0 < V₀)
    {rb : ℝ × ℝ → ℝ}
    (hRadius : ContinuousOn (fun V => rb (uIn,V)) (Icc (b0VGamma n uIn) V₀))
    (hMono : StrictMonoOn (fun V => rb (uIn,V)) (Icc (b0VGamma n uIn) V₀))
    (hCenter : rb (uIn,b0VGamma n uIn) = 0) (ρ : ℝ) :
    (∃ v', (uIn,v') ∈ b0D uIn ∧ ρ = rb (uIn,b0Vchart n v')) ↔
      ρ ∈ Ico 0 (rb (uIn,0)) := by
  let a := b0VGamma n uIn
  have ha : a < 0 := b0Vchart_neg hu
  have hSub : Icc a 0 ⊆ Icc a V₀ := Icc_subset_Icc_right hV₀.le
  have haMem : a ∈ Icc a V₀ := ⟨le_rfl,ha.le.trans hV₀.le⟩
  have hZeroMem : (0 : ℝ) ∈ Icc a V₀ := ⟨ha.le,hV₀.le⟩
  constructor
  · rintro ⟨v', hv', rfl⟩
    have hChartNeg := b0Vchart_neg (n := n) hv'.2.2
    have hChartMem : b0Vchart n v' ∈ Icc a V₀ :=
      ⟨(b0Vchart_le_iff hn hu hv'.2.2).2 hv'.2.1,hChartNeg.le.trans hV₀.le⟩
    exact ⟨hCenter ▸ hMono.monotoneOn haMem hChartMem hChartMem.1,
      hMono hChartMem hZeroMem hChartNeg⟩
  · intro hρ
    have hr : ρ ∈ Icc (rb (uIn,a)) (rb (uIn,0)) := ⟨hCenter ▸ hρ.1,hρ.2.le⟩
    obtain ⟨V,hV,hVeq⟩ := intermediate_value_Icc ha.le (hRadius.mono hSub) hr
    have hVNeg : V < 0 := by
      rcases hV.2.lt_or_eq with h | rfl
      · exact h
      · exact False.elim (hρ.2.ne hVeq.symm)
    have hvNeg := b0vOfV_neg (n := n) hVNeg
    have hInv := b0Vchart_b0vOfV hn hVNeg
    refine ⟨b0vOfV n V, ⟨le_rfl, ?_, hvNeg⟩, ?_⟩
    · exact (b0Vchart_le_iff hn hu hvNeg).mp (hInv.symm ▸ hV.1)
    · rw [hInv]
      exact hVeq.symm

/-- Equal physical radius can be attained on a fixed negative prefix once
the radius error is smaller than the distance to the endpoints. -/
theorem firstStrip_negativeIncomingMatch_of_margin {n : ℕ} (hn : 1 ≤ n)
    {uIn V₀ v ρ δ : ℝ} (hu : uIn < 0) (hV₀ : 0 < V₀)
    {rb : ℝ × ℝ → ℝ}
    (hRadius : ContinuousOn (fun V => rb (uIn,V)) (Icc (b0VGamma n uIn) V₀))
    (hMono : StrictMonoOn (fun V => rb (uIn,V)) (Icc (b0VGamma n uIn) V₀))
    (hCenter : rb (uIn,b0VGamma n uIn) = 0)
    (hLo : δ ≤ rb (uIn,b0Vchart n v))
    (hHi : rb (uIn,b0Vchart n v) + δ ≤ rb (uIn,0))
    (hDiff : |ρ - rb (uIn,b0Vchart n v)| < δ) :
    ∃ v', (uIn,v') ∈ b0D uIn ∧ ρ = rb (uIn,b0Vchart n v') := by
  have hError := abs_lt.mp hDiff
  exact (firstStrip_negativeIncomingRange hn hu hV₀ hRadius hMono hCenter ρ).mpr
    ⟨by linarith only [hLo,hError.1], by linarith only [hHi,hError.2]⟩

/-- The exact frozen radius-matching clause reduces to the strict
inequality at the upper edge, once the incoming perturbed radius is
nonnegative and increasing. -/
theorem firstStrip_frozenIncomingMatch_iff {n : ℕ} (hn : 1 ≤ n)
    {c Λ uIn V₀ ε : ℝ} (hu : uIn < 0) (hV₀ : 0 < V₀)
    {r rb re : ℝ × ℝ → ℝ}
    (hDomain : regionI c Λ uIn ∪ regionII c Λ uIn = b0D uIn)
    (hPullback : EqOn r (rb ∘ toUV n) (b0D uIn))
    (hRadius : ContinuousOn (fun V => rb (uIn,V)) (Icc (b0VGamma n uIn) V₀))
    (hMono : StrictMonoOn (fun V => rb (uIn,V)) (Icc (b0VGamma n uIn) V₀))
    (hCenter : rb (uIn,b0VGamma n uIn) = 0)
    (hTime : uIn ≤ uEpsVal ε)
    (hEdge : vCurve ((1 - ε) * c) Λ uIn ≤ vCurve ((1 - ε) * c) Λ (uEpsVal ε))
    (hNonneg : ∀ v, (uIn,v) ∈ regionIIEpsS1Set c Λ uIn ε → 0 ≤ re (uIn,v))
    (hIncreasing : MonotoneOn (fun v => re (uIn,v))
      (Icc (vCurve ((1 - ε) * c) Λ uIn) (vCurve ((1 - ε) * c) Λ (uEpsVal ε)))) :
    (∀ v, (uIn,v) ∈ regionIIEpsS1Set c Λ uIn ε →
      ∃ v', (uIn,v') ∈ regionI c Λ uIn ∪ regionII c Λ uIn ∧ re (uIn,v) = r (uIn,v')) ↔
      re (uIn, vCurve ((1 - ε) * c) Λ (uEpsVal ε)) < rb (uIn,0) := by
  let w := vCurve ((1 - ε) * c) Λ (uEpsVal ε)
  have hw : (uIn,w) ∈ regionIIEpsS1Set c Λ uIn ε := ⟨le_rfl,hTime,hEdge,le_rfl⟩
  have hRange (ρ : ℝ) :
      (∃ v', (uIn,v') ∈ regionI c Λ uIn ∪ regionII c Λ uIn ∧ ρ = r (uIn,v')) ↔
        ρ ∈ Ico 0 (rb (uIn,0)) := by
    rw [hDomain, ← firstStrip_negativeIncomingRange hn hu hV₀ hRadius hMono hCenter ρ]
    constructor <;> rintro ⟨v',hv',h⟩
    · exact ⟨v',hv',h.trans (hPullback hv')⟩
    · exact ⟨v',hv',h.trans (hPullback hv').symm⟩
  constructor
  · intro h
    exact ((hRange _).mp (h w hw)).2
  · intro h v hv
    apply (hRange _).mpr
    refine ⟨hNonneg v hv, ?_⟩
    exact (hIncreasing ⟨hv.2.2.1,hv.2.2.2⟩ ⟨hEdge,le_rfl⟩ hv.2.2.2).trans_lt h

/-- The corrected frozen background supplies the radial datum on the
original incoming interval, with its inverse, seam jets, and positive
margin. The width is the same one quantified by the background premise. -/
theorem firstStrip_frozenIncomingConeData {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ Cbg : ℝ} (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀)
    {Ω r φ ΩV rV φV : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV)
    (hD : regionI (b0c n) Λ a ∪ regionII (b0c n) Λ a = b0D a) :
    let R := fun q : ℝ × ℝ => if q.2 < 0 then r (q.1,b0vOfV n q.2) else rV q
    let F := fun q : ℝ × ℝ => if q.2 < 0 then φ (q.1,b0vOfV n q.2) else φV q
    let I := Icc (b0VGamma n a) V₀
    let J := Icc 0 (R (a,V₀))
    let f := RiiEps.backgroundConeData n a V₀ R F
    let r₀ := R (a,0)
    ∃ B > 0, ∃ δ > 0,
      ContDiffOn ℝ 3 f J ∧
      (∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ| ≤ B) ∧
      (∀ j : ℕ, j ≤ 3 →
        iteratedDerivWithin j f (Icc 0 r₀) r₀ = iteratedDerivWithin j f J r₀ ∧
        iteratedDerivWithin j f (Icc r₀ (R (a,V₀))) r₀ = iteratedDerivWithin j f J r₀) ∧
      (∀ v ∈ Icc (a/2) 0,
        δ ≤ R (a,b0Vchart n v) ∧ R (a,b0Vchart n v) ≤ R (a,V₀) - δ) ∧
      (∀ v ∈ Icc (a/2) 0,
        0 < partialV (b0P n a V₀) R (a,b0Vchart n v) ∧
        |partialV (b0P n a V₀) F (a,b0Vchart n v)| ≤ B) ∧
      StrictMonoOn (fun V => R (a,V)) I ∧
      (∀ V ∈ I, f (R (a,V)) = F (a,V)) := by
  intro R F I J f r₀
  obtain ⟨hFull,hSol,_,_,_,hCenter,_,hSlope⟩ :=
    firstStrip_fullConeBackground hn hΛ ha hV₀ hBg hD
  rw [hFull] at hSol hSlope
  obtain ⟨B,hB,δ,hδ,hDiff,hBound,hJets,hMargin,hDerivative⟩ :=
    firstStrip_backgroundConeData_of_exteriorSlope hn hΛ ha hV₀ hSol hCenter
      (fun V hV => hSlope (a,V) ⟨le_rfl,ha,(b0Vchart_neg ha).le.trans hV.1,hV.2⟩)
  obtain ⟨hMono,hInverse⟩ := firstStrip_backgroundIncomingInverse ha hSol
    (fun V hV => hSlope (a,V) ⟨le_rfl,ha,hV.1,hV.2⟩)
  exact ⟨B,hB,δ,hδ,hDiff,hBound,hJets,hMargin,hDerivative,hMono,hInverse⟩

/-- The structural existence clauses supply both hypotheses on the
perturbed incoming radius in the frozen matching criterion. -/
theorem firstStrip_frozenIncomingMatch_of_solution {n : ℕ} (hn : 1 ≤ n)
    {c Λ uIn V₀ ε : ℝ} (hu : uIn < 0) (hV₀ : 0 < V₀)
    {r rb Ωε rε φε : ℝ × ℝ → ℝ}
    (hDomain : regionI c Λ uIn ∪ regionII c Λ uIn = b0D uIn)
    (hPullback : EqOn r (rb ∘ toUV n) (b0D uIn))
    (hRadius : ContinuousOn (fun V => rb (uIn,V)) (Icc (b0VGamma n uIn) V₀))
    (hMono : StrictMonoOn (fun V => rb (uIn,V)) (Icc (b0VGamma n uIn) V₀))
    (hCenter : rb (uIn,b0VGamma n uIn) = 0)
    (hTime : uIn ≤ uEpsVal ε)
    (hEdge : vCurve ((1 - ε) * c) Λ uIn ≤ vCurve ((1 - ε) * c) Λ (uEpsVal ε)) :
    let S := regionIIEpsS1Set c Λ uIn ε
    let D := regionIEpsSet c Λ uIn ε ∪ S
    IsDoubleNullSolution 3 Λ D Ωε rε φε →
    HasCenterData D (phiCenterLog ((1 - ε) * c)) Ωε rε φε →
    (∀ p ∈ D, 0 < partialV D rε p) →
    ((∀ v, (uIn,v) ∈ S →
      ∃ v', (uIn,v') ∈ regionI c Λ uIn ∪ regionII c Λ uIn ∧ rε (uIn,v) = r (uIn,v')) ↔
      rε (uIn, vCurve ((1 - ε) * c) Λ (uEpsVal ε)) < rb (uIn,0)) := by
  intro S D hsol hcenter hSlope
  refine firstStrip_frozenIncomingMatch_iff hn hu hV₀ hDomain hPullback
    hRadius hMono hCenter hTime hEdge (fun v hv => (hcenter.1 _ (Or.inr hv)).1) ?_
  let I := Icc (vCurve ((1 - ε) * c) Λ uIn) (vCurve ((1 - ε) * c) Λ (uEpsVal ε))
  have hMap : MapsTo (fun v => (uIn,v)) I D :=
    fun _ hv => Or.inr ⟨le_rfl,hTime,hv.1,hv.2⟩
  have hr := hsol.2.2.2.1
  have hDer (v : ℝ) (hv : v ∈ I) :=
    B0.hasDerivWithinAt_vslice (hr.differentiableOn (by norm_num) _ (hMap hv)) hMap
  exact (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (hr.continuousOn.comp (by fun_prop) hMap)
    (fun v hv => (hDer v (interior_subset hv)).mono interior_subset)
    (fun v hv => hSlope _ (hMap (interior_subset hv)))).monotoneOn

/-- A radial profile representing the scalar on a nontrivial closed
incoming segment reads the frozen two Bondi derivatives, including at
both endpoints of the segment. -/
theorem firstStrip_profileBondiJets {D : Set (ℝ × ℝ)} {u l r : ℝ}
    {R Φ : ℝ × ℝ → ℝ} {J : Set ℝ} {f : ℝ → ℝ} (hlr : l < r)
    (hD : UniqueDiffOn ℝ D) (hJ : UniqueDiffOn ℝ J)
    (hCone : ∀ v ∈ Icc l r, (u,v) ∈ D)
    (hR : ContDiffOn ℝ 2 R D) (hΦ : ContDiffOn ℝ 2 Φ D)
    (hSlope : ∀ p ∈ D, 0 < partialV D R p)
    (hf : ContDiffOn ℝ 2 f J)
    (hMap : MapsTo (fun v => R (u,v)) (Icc l r) J)
    (hTrace : ∀ v ∈ Icc l r, f (R (u,v)) = Φ (u,v)) :
    ∀ v ∈ Icc l r,
      iteratedDerivWithin 1 f J (R (u,v)) = bondiDr1 D R Φ (u,v) ∧
      iteratedDerivWithin 2 f J (R (u,v)) = bondiDr2 D R Φ (u,v) := by
  have hRadius (v : ℝ) (hv : v ∈ Icc l r) :=
    GammaCe.trace_hasDerivWithinAt hCone (hR.differentiableOn (by norm_num) _ (hCone v hv))
  have hFirst (v : ℝ) (hv : v ∈ Icc l r) :
      derivWithin f J (R (u,v)) = bondiDr1 D R Φ (u,v) := by
    have hd := (hf.differentiableOn (by norm_num) _ (hMap hv)).hasDerivWithinAt
    have hchain := hd.comp v (hRadius v hv) hMap
    have hphys := GammaCe.trace_hasDerivWithinAt hCone
      (hΦ.differentiableOn (by norm_num) _ (hCone v hv))
    exact (eq_div_iff (hSlope _ (hCone v hv)).ne').2
      ((uniqueDiffOn_Icc hlr v hv).eq_deriv _ hchain (hphys.congr_of_mem hTrace hv))
  have hΦV := DoubleNull.contDiffOn_partialV (n := 1) hΦ hD
  have hRV := DoubleNull.contDiffOn_partialV (n := 1) hR hD
  have hRadial : ContDiffOn ℝ 1 (bondiDr1 D R Φ) D :=
    hΦV.div hRV (fun p hp => (hSlope p hp).ne')
  have hf' := hf.derivWithin hJ (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  intro v hv
  have hDiff := hRadial.differentiableOn one_ne_zero _ (hCone v hv)
  have hDer := (hf'.differentiableOn one_ne_zero _ (hMap hv)).hasDerivWithinAt
  have hChain := hDer.comp v (hRadius v hv) hMap
  have hPhys := GammaCe.trace_hasDerivWithinAt hCone hDiff
  have hSecond := (uniqueDiffOn_Icc hlr v hv).eq_deriv _ hChain
    (hPhys.congr_of_mem hFirst hv)
  refine ⟨by simpa only [iteratedDerivWithin_one] using hFirst v hv, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDerivWithin_succ', iteratedDerivWithin_one]
  exact (eq_div_iff (hSlope _ (hCone v hv)).ne').2 hSecond

/-- Read the audited profile convergence at a pair with equal radius.
The existence of the physical comparison point is governed separately by
the strict inequality in `firstStrip_frozenIncomingMatch_of_solution`. -/
theorem firstStrip_frozenIncomingBounds_at_match
    {S D Dbg : Set (ℝ × ℝ)} {u C ε : ℝ}
    {r Φ rBg ΦBg : ℝ × ℝ → ℝ} {J : Set ℝ} {f : ℝ → ℝ} :
    let chart := Gt36.bondiMap r
    let Jε := BondiConv2.fixedUSlice (chart '' S) u
    let fε := fun ρ => Φ (Function.invFunOn chart S (u,ρ))
    (∀ ρ ∈ Jε, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fε Jε ρ - iteratedDerivWithin i f J ρ| ≤ C * ε) →
    (∀ v, (u,v) ∈ S →
      fε (r (u,v)) = Φ (u,v) ∧
      iteratedDerivWithin 1 fε Jε (r (u,v)) = bondiDr1 D r Φ (u,v) ∧
      iteratedDerivWithin 2 fε Jε (r (u,v)) = bondiDr2 D r Φ (u,v)) →
    (∀ v, (u,v) ∈ Dbg →
      f (rBg (u,v)) = ΦBg (u,v) ∧
      iteratedDerivWithin 1 f J (rBg (u,v)) = bondiDr1 Dbg rBg ΦBg (u,v) ∧
      iteratedDerivWithin 2 f J (rBg (u,v)) = bondiDr2 Dbg rBg ΦBg (u,v)) →
    ∀ v v', (u,v) ∈ S → (u,v') ∈ Dbg → r (u,v) = rBg (u,v') →
      |Φ (u,v) - ΦBg (u,v')| ≤ C * ε ∧
      |bondiDr1 D r Φ (u,v) - bondiDr1 Dbg rBg ΦBg (u,v')| ≤ C * ε ∧
      |bondiDr2 D r Φ (u,v) - bondiDr2 Dbg rBg ΦBg (u,v')| ≤ C * ε := by
  intro chart Jε fε hConv hE hB v v' hv hv' hEq
  have hr : r (u,v) ∈ Jε := ⟨(u,v),hv,rfl⟩
  obtain ⟨hE₀,hE₁,hE₂⟩ := hE v hv
  obtain ⟨hB₀,hB₁,hB₂⟩ := hB v' hv'
  rw [← hEq] at hB₀ hB₁ hB₂
  exact ⟨by simpa only [iteratedDerivWithin_zero,hE₀,hB₀] using hConv _ hr 0 (by omega),
    by simpa only [hE₁,hB₁] using hConv _ hr 1 (by omega),
    by simpa only [hE₂,hB₂] using hConv _ hr 2 le_rfl⟩

end CriticalCollapse.Cond
