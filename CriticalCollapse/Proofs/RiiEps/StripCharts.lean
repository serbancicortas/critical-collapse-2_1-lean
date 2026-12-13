module

public import CriticalCollapse.Proofs.Gt36.BondiRegularity
public import CriticalCollapse.Proofs.RiiEps.ModelBondi
public import CriticalCollapse.Proofs.RiiEps.RadialChart
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2

/-- Graph node RIIE2-M (source L.2697 and L.2721): the radial domain of
the actual closed strip is the closed interval between its endpoint radii.
This also proves uniqueness of radial derivatives at both endpoints. -/
theorem strip_bondi_slice {uIn uEnd wEnd u L : ℝ}
    {Omega2 r phi : ℝ × ℝ → ℝ}
    (hw : wEnd < 0) (hu : u ∈ Icc uIn uEnd)
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi)
    (hv : ∀ p ∈ strip uIn uEnd wEnd, 0 < partialV (strip uIn uEnd wEnd) r p) :
    fixedUSlice (bondiMap r '' strip uIn uEnd wEnd) u =
      Icc (r (u,wEnd)) (r (u,0)) ∧ r (u,wEnd) < r (u,0) := by
  let D := strip uIn uEnd wEnd
  let R := fun w => r (u,w)
  have hr : ContDiffOn ℝ 3 R (Icc wEnd 0) :=
    (hsol.2.2.2.1.of_le (by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hw => ⟨hu,hw⟩)
  have hpos : ∀ w ∈ Icc wEnd 0, 0 < derivWithin R (Icc wEnd 0) w := by
    intro w hwI
    have he := (fixed_slice_hasDeriv (hsol.2.2.2.1.differentiableOn (by norm_num)
      (u,w) ⟨hu,hwI⟩)).mono (show Icc wEnd 0 ⊆ fixedUSlice D u from fun _ h => ⟨hu,h⟩)
    rw [he.derivWithin (uniqueDiffOn_Icc hw w hwI)]
    exact hv (u,w) ⟨hu,hwI⟩
  obtain ⟨hends,hmap,_,_,_⟩ := radial_compact_chart (F := fun _ => (0 : ℝ))
    hw hr contDiffOn_const hpos
  have hmono : StrictMonoOn R (Icc wEnd 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hr.continuousOn
      (fun w hwI => ((hr.differentiableOn (by norm_num) w (interior_subset hwI)).hasDerivWithinAt).mono interior_subset)
      (fun w hwI => hpos w (interior_subset hwI))
  have himage := hr.continuousOn.image_Icc_of_monotoneOn hw.le hmono.monotoneOn
  refine ⟨?_,hends⟩
  rw [← himage]
  ext rho
  constructor
  · rintro ⟨⟨v,w⟩,hp,he⟩
    have heU : v = u := congrArg Prod.fst he
    subst v
    exact ⟨w,hp.2,congrArg Prod.snd he⟩
  · rintro ⟨w,hwI,rfl⟩
    exact ⟨(u,w),⟨hu,hwI⟩,rfl⟩

/-- Graph node RIIE2-M (source L.896–898 and L.2721): construct the
canonical one-sided Bondi inverse on the entire compact strip. The scalar,
gamma and gammabar are C3 on the image; the null scalar derivative is C2.
All four pullbacks are proved, rather than assumed as chart hypotheses. -/
theorem strip_bondi_fields {uIn uEnd wEnd L : ℝ}
    {Omega2 r phi : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi)
    (hv : ∀ p ∈ strip uIn uEnd wEnd, 0 < partialV (strip uIn uEnd wEnd) r p) :
    let D := strip uIn uEnd wEnd
    let B := bondiMap r '' D
    let inv := Function.invFunOn (bondiMap r) D
    let Phi := phi ∘ inv
    let gamma := bondiGamma D Omega2 r ∘ inv
    let bar := bondiGammabar D r ∘ inv
    let N := partialU D phi ∘ inv
    ContDiffOn ℝ 3 Phi B ∧ ContDiffOn ℝ 3 gamma B ∧
    ContDiffOn ℝ 3 bar B ∧ ContDiffOn ℝ 2 N B ∧
    EqOn (Phi ∘ bondiMap r) phi D ∧
    EqOn (gamma ∘ bondiMap r) (bondiGamma D Omega2 r) D ∧
    EqOn (bar ∘ bondiMap r) (bondiGammabar D r) D ∧
    EqOn (N ∘ bondiMap r) (partialU D phi) D := by
  let D := strip uIn uEnd wEnd
  have hcompact : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hsections : ∀ u : ℝ, ({w : ℝ | (u,w) ∈ D}).OrdConnected := by
    intro u
    by_cases hu : u ∈ Icc uIn uEnd
    · convert ordConnected_Icc (a := wEnd) (b := 0) using 1
      ext w
      change (u ∈ Icc uIn uEnd ∧ w ∈ Icc wEnd 0) ↔ w ∈ Icc wEnd 0
      simp only [hu,true_and]
    · convert (ordConnected_empty : (∅ : Set ℝ).OrdConnected) using 1
      ext w
      change (u ∈ Icc uIn uEnd ∧ w ∈ Icc wEnd 0) ↔ False
      simp only [hu,false_and]
  obtain ⟨_,hleft,_,_,hinv,hg,hb,hp⟩ := gt36_compact_bondi hsol hcompact hsections hv
  have hN := Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.2.1
  have hn : ContDiffOn ℝ 2 (partialU D phi ∘ Function.invFunOn (bondiMap r) D)
      (bondiMap r '' D) :=
    hN.comp (hinv.of_le (by norm_num)) (surjOn_image (bondiMap r) D).mapsTo_invFunOn
  refine ⟨hp,hg,hb,hn,?_,?_,?_,?_⟩ <;>
    intro p hpD <;> simp only [Function.comp_apply,hleft hpD]

end CriticalCollapse.RiiEps
