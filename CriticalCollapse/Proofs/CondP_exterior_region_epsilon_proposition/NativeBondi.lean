module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedBondi
public import CriticalCollapse.Proofs.P66ExtA.ExteriorAssembly
public import CriticalCollapse.Proofs.P66ExtA.DevelopmentIdentification

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull P66ExtA

/-- Read the Bondi profile regularity and iterated derivatives in the
native formulation, using the image of the whole fixed-`u` slice. -/
theorem exteriorNative_bondiProfile {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u lo hi : ℝ} {m : ℕ} (hlo : lo < hi)
    (hSlice : BondiConv2.fixedUSlice D u = Icc lo hi)
    (hr : ContDiffOn ℝ 4 r D)
    (hSlope : ∀ v ∈ Icc lo hi, 0 < partialV D r (u,v)) :
    let R := fun v => r (u,v)
    let J := Icc (R lo) (R hi)
    let P := fun ρ => f (u,Function.invFunOn R (Icc lo hi) ρ)
    (R '' BondiConv2.fixedUSlice D u = J) ∧
    EqOn (exteriorBondiRadialAt D r f 0 u) P J ∧
    (ContDiffOn ℝ m P J →
      (∀ i < m, DifferentiableOn ℝ ((BdBondi.radial D r)^[i] f) D) →
      ∀ i ≤ m, ∀ v ∈ Icc lo hi,
        exteriorBondiRadialAt D r f i u (R v) = ((BdBondi.radial D r)^[i] f) (u,v)) := by
  intro R J P
  have hMap : MapsTo (fun v => (u,v)) (Icc lo hi) D := fun v hv =>
    show v ∈ BondiConv2.fixedUSlice D u from hSlice.symm ▸ hv
  have hR (v : ℝ) (hv : v ∈ Icc lo hi) :
      0 < derivWithin R (Icc lo hi) v := by
    rw [(GammaCe.trace_hasDerivWithinAt hMap
      (hr.differentiableOn (by decide) _ (hMap hv))).derivWithin (uniqueDiffOn_Icc hlo v hv)]
    exact hSlope v hv
  obtain ⟨_,hImage,_,_,_,_⟩ := P66ExtB.radialChart_interval (r := R) hlo
    (hr.comp (contDiffOn_const.prodMk contDiffOn_id) hMap) hR
  refine ⟨by rw [hSlice]; exact hImage,?_,?_⟩
  · intro ρ _
    simp only [exteriorBondiRadialAt,hSlice,iteratedDerivWithin_zero,R,P]
  · intro hReg hIter i hi v hv
    have eq := exteriorBondi_profileJets hlo hr hMap hSlope hReg hIter i hi v hv
    unfold exteriorBondiRadialAt
    simp only [hSlice]
    rwa [← hImage] at eq

/-- On a closed outgoing slice, a smooth spacetime field has the same
radius derivatives in the native profile and in the double-null formula. -/
theorem exteriorNative_radialJets {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u lo hi : ℝ} {m : ℕ} (hm : m ≤ 3) (hlo : lo < hi)
    (hSlice : BondiConv2.fixedUSlice D u = Icc lo hi)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 4 r D)
    (hPos : ∀ p ∈ D, 0 < partialV D r p) (hf : ContDiffOn ℝ m f D) :
    ∀ j ≤ m, ∀ v ∈ Icc lo hi,
      exteriorBondiRadialAt D r f j u (r (u,v)) = ((BdBondi.radial D r)^[j] f) (u,v) := by
  have hMap : MapsTo (fun v => (u,v)) (Icc lo hi) D := fun v hv =>
    show v ∈ BondiConv2.fixedUSlice D u from hSlice.symm ▸ hv
  have hR (v : ℝ) (hv : v ∈ Icc lo hi) :
      0 < derivWithin (fun z => r (u,z)) (Icc lo hi) v := by
    rw [(GammaCe.trace_hasDerivWithinAt hMap
      (hr.differentiableOn (by decide) _ (hMap hv))).derivWithin (uniqueDiffOn_Icc hlo v hv)]
    exact hPos _ (hMap hv)
  obtain ⟨_,_,hInv,_,_,hReg⟩ := P66ExtB.radialChart_interval hlo
    (hr.comp (contDiffOn_const.prodMk contDiffOn_id) hMap) hR
  apply (exteriorNative_bondiProfile (m := m) hlo hSlice hr (fun _ hv => hPos _ (hMap hv))).2.2
  · exact (hf.comp (contDiffOn_const.prodMk contDiffOn_id) hMap).comp
      (hReg.of_le (by exact_mod_cast (show m ≤ 4 by omega))) hInv
  · intro i hi
    interval_cases m
    · omega
    · obtain rfl : i = 0 := by omega
      exact hf.differentiableOn (by decide)
    · interval_cases i
      · exact hf.differentiableOn (by decide)
      · have h := RiiEps.radial_operator_contDiffOn hD (hr.of_le (by decide)) hf
          (fun p hp => (hPos p hp).ne')
        exact h.differentiableOn (by decide)
    · exact exteriorBondi_regularity hD hr hPos hf i hi

/-- The radius image and its profile depend only on the values on the
fixed incoming slice. -/
theorem exteriorNative_profile_congr
    {D : Set (ℝ × ℝ)} {u : ℝ} {r r' f f' : ℝ × ℝ → ℝ}
    (hr : EqOn r r' D) (hf : EqOn f f' D)
    (hinj : InjOn (fun v => r' (u,v)) (BondiConv2.fixedUSlice D u)) :
    let I := BondiConv2.fixedUSlice D u
    let R := fun v => r (u,v)
    let R' := fun v => r' (u,v)
    R '' I = R' '' I ∧
    EqOn (fun ρ => f (u,Function.invFunOn R I ρ))
      (fun ρ => f' (u,Function.invFunOn R' I ρ)) (R' '' I) := by
  intro I R R'
  have eR : EqOn R R' I := fun v hv => hr (show (u,v) ∈ D from hv)
  have hR : InjOn R I := fun v hv w hw h => hinj hv hw ((eR hv).symm.trans (h.trans (eR hw)))
  refine ⟨eR.image_eq,?_⟩
  rintro ρ ⟨v,hv,rfl⟩
  change f (u,Function.invFunOn R I (R' v)) = f' (u,Function.invFunOn R' I (R' v))
  have hLeft := hR.leftInvOn_invFunOn hv
  rw [eR hv] at hLeft
  rw [hLeft,hinj.leftInvOn_invFunOn hv]
  exact hf (show (u,v) ∈ D from hv)

end CriticalCollapse.Cond
