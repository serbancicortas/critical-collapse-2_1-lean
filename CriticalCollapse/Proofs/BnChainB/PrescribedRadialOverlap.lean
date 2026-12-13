module

public import CriticalCollapse.Proofs.BnChainB.PrescribedMixedOverlap
public import CriticalCollapse.Proofs.BnChainA.PrescribedOldChart
public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets
public import CriticalCollapse.Proofs.BnChainA.NativeRegionalRestriction

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 BnChainA DoubleNull Elem GammaCe Geom LocRi191

/-- Graph nodes BN-05d and BN-05e (BRANCH-NEGATIVE L.168–174).
The retained and full prescribed members agree on the physical
overlap. The native outgoing chart is extended to the centre of
the incoming cone before applying mixed uniqueness. -/
theorem bn05_prescribed_radial_overlap
    {n : ℕ} (hn : 1 ≤ n) {Λ u t b vStar V₀ cut : ℝ}
    (hΛ : Λ < 0) (hu : u < t) (htb : t < b) (hb : b < 0)
    (hStar : vStar < 0) (htStar : t ≤ vStar) (hCut : cut ∈ Ioc 0 V₀)
    {K Ki a R Φ : ℝ → ℝ} {Ωd rd φd Ω r φ : ℝ × ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K Ki (Icc (b0VGamma n t) V₀) (Icc t (K V₀)))
    (hKc : EqOn K (inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VGamma n b)))
    (d : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀)) centerLine a Ωd rd φd)
    (hOut : ∀ V ∈ Icc (b0VGamma n t) V₀, d.radius (t,K V) = R V ∧ d.scalar (t,K V) = Φ V) :
    let H := bnc01CommonCoordinate n vStar
    let D := kM u t (H cut)
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, p ∉ centerLine → 0 < r p) →
    (∀ p ∈ D ∩ centerLine, r p = 0 ∧ partialV D r p = 1/2 ∧ Ω p = 1 ∧ φ p = a p.1) →
    (∀ y ∈ Icc t (H cut), 0 < partialV D r (t,y)) →
    (∀ V ∈ Icc (b0VGamma n t) cut, r (t,H V) = R V ∧ φ (t,H V) = Φ V) →
    ∀ s ∈ Icc u t, ∀ V ∈ Icc (b0VGamma n t) cut,
      (s,K V) ∈ d.domain → r (s,H V) = d.radius (s,K V) ∧ φ (s,H V) = d.scalar (s,K V) := by
  intro H D hSol hPos hCentre hSlope hTrace
  let A := b0VGamma n u
  let L := b0VGamma n t
  let Hi := invFunOn H (Icc A V₀)
  have ht := htb.trans hb
  have hAL : A < L := (b0Vchart_lt_iff hn (hu.trans ht) ht).2 hu
  have hL : L < 0 := b0Vchart_neg ht
  have hV₀ := hCut.1.trans_le hCut.2
  have hHA : H A = u := bnc01_common_centre hn hStar (hu.le.trans htStar)
  have hHL : H L = t := bnc01_common_centre hn hStar htStar
  have hH : IsIncrDiffeoOn 4 H Hi (Icc A V₀) (Icc u (H V₀)) := by
    rw [← hHA]
    exact (bnc01_common_compact_charts hn hStar (hAL.trans (hL.trans hV₀))).1
  have hm : StrictMono H := (bnc01_common_smooth hn hStar).2.1
  obtain ⟨Γ,hΓ,hΓcentre,hΓchart,_,_⟩ :=
    bndO1_extended_prescribed_chart hn hu htb hb hV₀ hK hKc
  let χ := Γ ∘ Hi
  have hχFull := bnc01_diffeomorphism_comp hH.symm hΓchart
  have hEnd : t < H cut := hHL ▸ hm (hL.trans hCut.1)
  have hCap : H cut ≤ H V₀ := hm.monotone hCut.2
  have hχ := (bnasm_native_chart_restrict hχFull
    ⟨le_rfl,hu.le.trans (hEnd.le.trans hCap)⟩ ⟨hu.le.trans hEnd.le,hCap⟩ (hu.trans hEnd)).1
  have hχAt (V : ℝ) (hV : V ∈ Icc L V₀) : χ (H V) = K V := by
    change Γ (Hi (H V)) = K V
    rw [hH.leftInvOn ⟨hAL.le.trans hV.1,hV.2⟩, hΓ hV]
  have hFixed : EqOn χ id (Icc u t) := by
    intro y hy
    have hyV : b0VGamma n y ∈ Icc A V₀ :=
      ⟨(b0Vchart_le_iff hn (hu.trans ht) (hy.2.trans_lt ht)).2 hy.1,
        (b0Vchart_neg (hy.2.trans_lt ht)).le.trans hV₀.le⟩
    have hyH : H (b0VGamma n y) = y := bnc01_common_centre hn hStar (hy.2.trans htStar)
    change Γ (Hi y) = y
    have hHi : Hi y = b0VGamma n y := (congrArg Hi hyH.symm).trans (hH.leftInvOn hyV)
    rw [hHi]
    exact hΓcentre y hy
  have hTop : χ (H cut) ≤ K V₀ := (hχFull.mapsTo ⟨hu.le.trans hEnd.le,hCap⟩).2
  have hMatch (y : ℝ) (hy : y ∈ Icc t (H cut)) :
      r (t,y) = d.radius (t,χ y) ∧ φ (t,y) = d.scalar (t,χ y) := by
    have hyH := hH.rightInvOn ⟨hu.le.trans hy.1,hy.2.trans hCap⟩
    have hyV : Hi y ∈ Icc L cut :=
      ⟨hm.le_iff_le.mp (by rw [hyH,hHL]; exact hy.1),
        hm.le_iff_le.mp (by rw [hyH]; exact hy.2)⟩
    have hχy : χ y = K (Hi y) := (congrArg χ hyH.symm).trans
      (hχAt _ ⟨hyV.1,hyV.2.trans hCut.2⟩)
    have h₁ := hTrace _ hyV
    have h₂ := hOut _ ⟨hyV.1,hyV.2.trans hCut.2⟩
    rw [hyH] at h₁
    rw [hχy]
    exact ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩
  have hAgree := bncdZ_retained_eq_prescribed_on_overlap hΛ hu hEnd hχ hFixed hTop d
    hSol hPos hCentre hSlope hMatch
  intro s hs V hV hMember
  have hVL : V ∈ Icc L V₀ := ⟨hV.1,hV.2.trans hCut.2⟩
  have hpt : (s,H V) ∈ D := ⟨hs.1,hs.2,hs.2.trans (hHL ▸ hm.monotone hV.1),
    hm.monotone hV.2⟩
  have hpd : (s,χ (H V)) ∈ d.domain := by
    rwa [hχAt V hVL]
  have h := (hAgree (s,H V) hpt hpd).2
  change r (s,H V) = d.radius (s,χ (H V)) ∧ φ (s,H V) = d.scalar (s,χ (H V)) at h
  rwa [hχAt V hVL] at h

end CriticalCollapse.BnChainB
