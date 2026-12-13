module

public import CriticalCollapse.Proofs.BnChainA.RegionalAdvance
public import CriticalCollapse.Proofs.BnChainA.ExteriorSeamTrace
public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets
public import CriticalCollapse.Proofs.BnChainA.NativeRegionalRestriction
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set BnChainB C3xCont212 DoubleNull Gcc258 Geom LocRi191 Rrx294

/-- BNASM-B2 ( L.49–59). Once the natural-width
exterior traces are identified in the actual integral coordinate,
continuation attaches the full rectangle to the attained mixed
development. The two lapse bounds then use one finite constant
for that fixed solution. -/
theorem bnasm_attach_integral_exterior
    {Λ uIn t L V V₀ lo hi η : ℝ} (hΛ : Λ < 0) (hu : uIn < t)
    (hLV : L ≤ V) (hV : V < 0) (hV₀ : 0 < V₀) (hlo : lo < 0) (hhi : 0 < hi)
    {K Ki W F w fi : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K Ki (Icc L V₀) (Icc t (K V₀)))
    (hK0 : t < K 0)
    (hW : IsIncrDiffeoOn 4 W F (Icc V V₀) (Icc lo hi))
    (hW0 : W 0 = 0) (hWtop : W V₀ = hi)
    (hw : IsIncrDiffeoOn 4 w fi (Icc V 0) (Icc lo 0))
    (hEq : EqOn w W (Icc V 0)) :
    let X := K V₀
    let χ := K ∘ F
    let χLeft := K ∘ fi
    let Q := kR uIn t 0 hi
    ∀ {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ωd rd φd : ℝ × ℝ → ℝ},
    MixedData 3 Λ uIn t X η a XL Ωd rd φd →
    (∀ x ∈ Icc t X, 0 < derivWithin (fun y => (XL y).1) (Icc t X) x) →
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2)),
    IsMaximalBackwardDevelopment d →
    strip2 uIn t V ⊆ (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain →
    ∀ {Ωs rs φs : ℝ × ℝ → ℝ},
    (∀ u ∈ Icc uIn t, 0 < Ωs (u,0) ∧
      Ωs (u,0) = paperChartLapse (Icc lo 0) χLeft d.lapse (u,0) ∧
      rs (u,0) = paperChartField χLeft d.radius (u,0) ∧
      φs (u,0) = paperChartField χLeft d.scalar (u,0)) →
    let XB := fun u => (rs (u,0),Real.log (Ωs (u,0)),φs (u,0))
    ∀ {XE : ℝ → ℝ × ℝ × ℝ},
    (∀ z ∈ Icc 0 hi, Real.exp (XE z).2.1 =
      paperChartLapse (Icc 0 hi) χ d.lapse (t,z) ∧
      (XE z).1 = paperChartField χ d.radius (t,z) ∧
      (XE z).2.2 = paperChartField χ d.scalar (t,z)) →
    ∀ (m : BackwardDevelopment 2 Λ Q (dataR uIn t 0 hi) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum t XB XE p).2.1)
      (fun p => (rectangleDatum t XB XE p).1) (fun p => (rectangleDatum t XB XE p).2.2)),
    IsDoubleNullSolution 3 Λ Q m.lapse m.radius m.scalar →
    (∀ p ∈ Q, 0 < m.radius p) →
    d.domain = kM uIn t X ∧
    (∀ p ∈ Q, m.lapse p = paperChartLapse (Icc 0 hi) χ d.lapse p ∧
      m.radius p = paperChartField χ d.radius p ∧
      m.scalar p = paperChartField χ d.scalar p) ∧
    ∃ M : ℝ, ∀ p ∈ d.domain, d.lapse p ≤ M := by
  intro X χ χLeft Q a XL Ωd rd φd hMixed hCone d hMax hCover
    Ωs rs φs hStrip XB XE hOut m hm hPos
  have hI0 : (0 : ℝ) ∈ Icc V V₀ := ⟨hV.le,hV₀.le⟩
  have hIV : V₀ ∈ Icc V V₀ := ⟨hV.le.trans hV₀.le,le_rfl⟩
  have hF0 : F 0 = 0 := by
    simpa only [hW0] using hW.leftInvOn hI0
  have hFhi : F hi = V₀ := by
    simpa only [hWtop] using hW.leftInvOn hIV
  have hSubK := (bnasm_native_chart_restrict hK
    (show V ∈ Icc L V₀ from ⟨hLV,hIV.1⟩) (show V₀ ∈ Icc L V₀ from ⟨hLV.trans hIV.1,le_rfl⟩)
    (hV.trans hV₀)).1
  have hComp : IsIncrDiffeoOn 4 χ (W ∘ Ki) (Icc lo hi) (Icc (K V) X) :=
    bnc01_diffeomorphism_comp hW.symm hSubK
  have hχL : EqOn χLeft χ (Icc lo 0) :=
    bnasm_p66_restrict_inverse hW hw (Icc_subset_Icc le_rfl hV₀.le) hEq
  have hχ0 : χ 0 = K 0 := congrArg K hF0
  have hχHi : χ hi = X := congrArg K hFhi
  have hχt : t < χ 0 := by rw [hχ0]; exact hK0
  have hχSub := (bnasm_native_chart_restrict hComp
    (show (0 : ℝ) ∈ Icc lo hi from ⟨hlo.le,hhi.le⟩)
    (show hi ∈ Icc lo hi from ⟨(hlo.trans hhi).le,le_rfl⟩) hhi).1
  have hStart : (uIn,χ 0) ∈ d.domain := by
    rw [hχ0]
    exact hCover (show (uIn,0) ∈ strip2 uIn t V from ⟨le_rfl,hu.le,hV.le,le_rfl⟩)
  have hTr (p : ℝ × ℝ) (hp : p ∈ dataR uIn t 0 hi) (_ : (p.1,χ p.2) ∈ d.domain) :
      m.lapse p = paperChartLapse (Icc 0 hi) χ d.lapse p ∧
      m.radius p = paperChartField χ d.radius p ∧
      m.scalar p = paperChartField χ d.scalar p :=
    bnasm_p66_rectangle_traces hlo hhi (hComp.contDiffOn.differentiableOn (by norm_num))
      hχL (fun _ _ => rfl) hOut hStrip m p hp
  have hUntil := bnasmB2_advance_from_native_reference hΛ hMixed hCone d hMax hhi hχSub
    hχt hχHi.le hStart hm hPos hTr
  have hReached : kM uIn t X ⊆ d.domain := by simpa only [hχHi] using hUntil
  have hMatch (p : ℝ × ℝ) (hp : p ∈ Q) :
      m.lapse p = paperChartLapse (Icc 0 hi) χ d.lapse p ∧
      m.radius p = paperChartField χ d.radius p ∧
      m.scalar p = paperChartField χ d.scalar p := by
    have hz := hχSub.mapsTo hp.2
    have hMem : (p.1,χ p.2) ∈ kM uIn t X :=
      ⟨hp.1.1,hp.1.2,hp.1.2.trans (hχt.le.trans hz.1),hz.2.trans_eq hχHi⟩
    exact bnasmB2_native_exterior_overlap d hχSub hχt hm hPos hTr p hp (hReached hMem)
  have hCompact : IsCompact d.domain := by
    rw [subset_antisymm d.sub hReached]
    exact isCompact_kM uIn t X
  have hBound : BddAbove (d.lapse '' d.domain) :=
    hCompact.bddAbove_image d.solution.2.2.1.continuousOn
  exact ⟨subset_antisymm d.sub hReached,hMatch,
    hBound.imp (fun _ hM p hp => hM ⟨p,hp,rfl⟩)⟩

end CriticalCollapse.BnChainA
