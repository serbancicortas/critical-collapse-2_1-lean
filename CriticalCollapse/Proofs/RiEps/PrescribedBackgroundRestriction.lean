module

public import CriticalCollapse.Proofs.RiEps.EpsilonBeforeCharacteristic
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull CentreExt Ri211 Riabc272 NCData GammaCe Elem

/-- The centre-normalized solution restricted to a past centre
triangle belongs to the landed uniqueness class. -/
private theorem centreTriangle_solution_of_restriction
    {D : Set (ℝ × ℝ)} {a b L : ℝ} {O r f : ℝ × ℝ → ℝ}
    {F : ℝ → ℝ} (hs : IsDoubleNullSolution 2 L D O r f)
    (hd : HasCenterData D F O r f) (hab : a < b)
    (hsub : centreTriangle a b ⊆ D) :
    P52gData.TriangleClass L a b F O r f := by
  have hUD := uniqueDiffOn_centreTriangle hab
  have hsol := Model2.isDoubleNullSolution_mono hs hsub hUD
  have hc := R1fu287.hasCenterData_mono hs hd hsub hUD
  have hdiag (t : ℝ) (ht : t ∈ Icc a b) : (t,t) ∈ centreTriangle a b :=
    ⟨ht.1,le_rfl,ht.2⟩
  exact ⟨hsol.2.2.1,hsol.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.1,
    hsol.2.2.2.2.2.1,hsol.2.2.2.2.2.2,
    fun t ht => (hc.1 _ (hdiag t ht)).2.mpr rfl,
    fun t ht => (hc.2 _ (hdiag t ht) rfl).1,
    fun t ht => (hc.2 _ (hdiag t ht) rfl).2.2.2.2.1,
    fun t ht => (hc.2 _ (hdiag t ht) rfl).2.1⟩

/-- Graph node RIE-HU (RIEOPEN-CLOSE §1.2): on the overlap of
two background strips the centre data identify all outgoing anomaly
jets, including the fourth radius jet, at off-centre points. -/
theorem backgroundRegionI_jets_eq_on_overlap
    {uIn c L K K' : ℝ} (hL : L < 0) (hK : 0 < K) (hK' : 0 < K') :
    let D := regionK (c^2) K uIn
    let E := regionK (c^2) K' uIn
    ∀ {O r f O' r' f' : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 L D O r f → IsDoubleNullSolution 3 L E O' r' f' →
      HasCenterData D (phiCenterLog c) O r f → HasCenterData E (phiCenterLog c) O' r' f' →
      ∀ p ∈ D, p ∈ E → p.1 < p.2 →
      (∀ j : ℕ, j ≤ 3 →
        iteratedFDerivWithin ℝ j O D p = iteratedFDerivWithin ℝ j O' E p ∧
        iteratedFDerivWithin ℝ j f D p = iteratedFDerivWithin ℝ j f' E p) ∧
      ∀ j : ℕ, j ≤ 4 →
        iteratedFDerivWithin ℝ j r D p = iteratedFDerivWithin ℝ j r' E p := by
  intro D E O r f O' r' f' hs ht hd he p hp hpe hpOff
  let T := centreTriangle p.1 p.2
  have hTD : T ⊆ D := riaEs_region_triangle (sq_nonneg c) hK hp
  have hTE : T ⊆ E := riaEs_region_triangle (sq_nonneg c) hK' hpe
  have hUD : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle hpOff
  have hpt : p ∈ T := ⟨le_rfl,hpOff.le,le_rfl⟩
  obtain ⟨hO,hr,hf⟩ := P52gData.stripUniq_triangle hL hpOff
    (centreTriangle_solution_of_restriction (LocRi191.gtContU_solution_two hs) hd hpOff hTD)
    (centreTriangle_solution_of_restriction (LocRi191.gtContU_solution_two ht) he hpOff hTE)
  have jet {g g' : ℝ × ℝ → ℝ} {j : ℕ}
      (hg : ContDiffOn ℝ j g D) (hg' : ContDiffOn ℝ j g' E) (heq : EqOn g g' T) :
      iteratedFDerivWithin ℝ j g D p = iteratedFDerivWithin ℝ j g' E p := by
    rw [← iteratedFDerivWithin_subset hTD hUD hs.2.1 hg hpt,
      ← iteratedFDerivWithin_subset hTE hUD ht.2.1 hg' hpt]
    exact iteratedFDerivWithin_congr heq hpt j
  constructor
  · intro j hj
    have hle : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    exact ⟨jet (hs.2.2.1.of_le hle) (ht.2.2.1.of_le hle) hO,
      jet (hs.2.2.2.2.1.of_le hle) (ht.2.2.2.2.1.of_le hle) hf⟩
  · intro j hj
    have hle : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    exact jet (hs.2.2.2.1.of_le hle) (ht.2.2.2.1.of_le hle) hr

/-- Graph node RIE-HU (RIEOPEN-CLOSE §1.2, prescribed development):
changing the background strip coefficient preserves the characteristic
data and hence all epsilon fields on the common Region I carrier. -/
theorem prescribedRegionI_eq_of_backgroundRestriction
    {uIn t c L eps K K' : ℝ} (hL : L < 0) (hK : 0 < K) (hK' : 0 < K')
    (ht : t < 0) (hut : uIn ≤ t) (hTop : t < vCurveEps c L eps t)
    (S T : NonCollapsingSolutionData t (vCurveEps c L eps t) eps L)
    (hS : S.domain = regionK (c^2) K uIn) (hT : T.domain = regionK (c^2) K' uIn)
    (hSE : S.domainEps = regionIEps uIn t c L eps)
    (hTE : T.domainEps = regionIEps uIn t c L eps)
    (hdS : HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi)
    (hdT : HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi)
    (hdSE : HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps)
    (hdTE : HasCenterData T.domainEps (phiCenterLog (cEps c eps)) T.OmegaEpsSq T.radiusEps T.phiEps) :
    ∀ p ∈ regionIEps uIn t c L eps,
      S.OmegaEpsSq p = T.OmegaEpsSq p ∧ S.radiusEps p = T.radiusEps p ∧ S.phiEps p = T.phiEps p := by
  let I := Icc t (vCurveEps c L eps t)
  have hEdge (v : ℝ) (hv : v ∈ I) : S.radius (t,v) = T.radius (t,v) ∧ S.phi (t,v) = T.phi (t,v) := by
    have hpS := S.cone v hv
    have hpT := T.cone v hv
    rcases hv.1.eq_or_lt with hdiag | hv'
    · subst v
      exact ⟨((hdS.1 _ hpS).2.mpr rfl).trans ((hdT.1 _ hpT).2.mpr rfl).symm,
        ((hdS.2 _ hpS rfl).2.1).trans ((hdT.2 _ hpT rfl).2.1).symm⟩
    · have hsubS : centreTriangle t v ⊆ S.domain := by
        rw [hS]
        exact riaEs_region_triangle (sq_nonneg c) hK (hS ▸ hpS)
      have hsubT : centreTriangle t v ⊆ T.domain := by
        rw [hT]
        exact riaEs_region_triangle (sq_nonneg c) hK' (hT ▸ hpT)
      obtain ⟨_,hr,hf⟩ := P52gData.stripUniq_triangle hL hv'
        (centreTriangle_solution_of_restriction (LocRi191.gtContU_solution_two S.solution) hdS hv' hsubS)
        (centreTriangle_solution_of_restriction (LocRi191.gtContU_solution_two T.solution) hdT hv' hsubT)
      exact ⟨hr ⟨le_rfl,hv'.le,le_rfl⟩,hf ⟨le_rfl,hv'.le,le_rfl⟩⟩
  apply RrChainA.r63b4_prescribedRegionI_eq hL ht hut hTop
    (hSE ▸ S.solutionEps) (hTE ▸ T.solutionEps) (hSE ▸ hdSE) (hTE ▸ hdTE)
  · intro v hv
    exact (S.radius_data v hv).trans ((hEdge v hv).1.trans (T.radius_data v hv).symm)
  · intro v hv
    exact (S.scalar_data v hv).trans ((congrArg ((1-eps)*·) (hEdge v hv).2).trans
      (T.scalar_data v hv).symm)
  · intro v hv
    rw [← hTE, T.dRadius_eq hv]
    exact T.dRadius_pos v hv

end CriticalCollapse.RiEps
