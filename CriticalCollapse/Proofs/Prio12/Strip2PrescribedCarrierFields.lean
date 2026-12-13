module

public import CriticalCollapse.Proofs.RrChainD.MixedConeChart
public import CriticalCollapse.Proofs.RrChainD.OriginalNegativeConeChart
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.EpsChainA.BackgroundTraces
public import CriticalCollapse.Proofs.RrChainC.StripConeIdentification

@[expose] public section

namespace CriticalCollapse.Prio12
open Set RrChainD B0 B0x287 BnChainA DoubleNull Elem EpsChainA GammaCe Geom LocRi191 NCData Rrx294

/-- Definition 6.1 (L.2303–2328). Restrict the common mixed development to
the two source cone charts. Their within-domain derivatives satisfy
the overlap conditions at the perturbed seam. The exterior carrier
uses only the portion currently covered by the maximal development.
Its domain and all three perturbed fields retain their literal pullback
form, so closed physical strip coverage yields the same carrier for G. -/
theorem strip2G_prescribedCarrierFields {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn t v b V₀ X eps κ : ℝ} (hΛ : Λ < 0)
    (hu : uIn < t) (htv : t < v) (hvb : v < b) (hb : b < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} {K J : ℝ → ℝ}
    (hBG : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hExt : ∀ p ∈ regionExt uIn V₀,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (hK : EqOn K (inverseOutgoingChart n) (Icc (b0Vchart n t) (b0Vchart n b)))
    (hJ : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    (hChart : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0Vchart n t) V₀))
      (Icc (b0Vchart n t) V₀) (Icc t (K V₀)))
    (hX : K V₀ = X)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a Ωd rd φd)
    (hCenter : HasCenterData d.domain a d.lapse d.radius d.scalar)
    (hTrace : ∀ V ∈ Icc (b0Vchart n t) V₀,
      d.radius (t,K V) = r (t,V) ∧ d.scalar (t,K V) = (1-eps)*φ (t,V)) :
    let B := b0Vchart n v
    ∃ D : NonCollapsingInteriorData t eps Λ,
    ∃ E : NonCollapsingExteriorData D v B V₀,
      D.domain = b0D uIn ∧ D.OmegaSq = paperLapse n Ω ∧
      D.radius = r ∘ toUV n ∧ D.phi = φ ∘ toUV n ∧
      E.domain = b0P n uIn V₀ ∧ E.OmegaSq = Ω ∧ E.radius = r ∧ E.phi = φ ∧
      E.domainEps = (Icc uIn t ×ˢ Icc B V₀) ∩ (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain ∧
      E.radiusEps = (fun p => d.radius (p.1,K p.2)) ∧
      E.phiEps = (fun p => d.scalar (p.1,K p.2)) ∧
      (∀ p ∈ E.domainEps, E.OmegaEpsSq p = d.lapse (p.1,K p.2)*J p.2) := by
  intro B
  let L := b0Vchart n t
  have hn1 : 1 ≤ n := by omega
  have ht := htv.trans (hvb.trans hb)
  have hu0 := hu.trans ht
  have hB : B < 0 := b0Vchart_neg (hvb.trans hb)
  have hLB : L < B := (b0Vchart_lt_iff hn1 ht (hvb.trans hb)).2 htv
  have hL : L < 0 := hLB.trans hB
  have hB₀ : B < V₀ := hB.trans hV₀
  have hMono := hChart.strictMonoOn
  have hDerive {a b : ℝ} (hab : a < b) (hSub : Icc a b ⊆ Icc L V₀) :
      IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc a b)) (Icc a b) (Icc (K a) (K b)) := by
    have hC := hChart.contDiffOn.mono hSub
    have hI : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
    have h := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      hI hC (by norm_num) (fun x hx => by
        rw [(hJ x).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)]
        exact (hJ x).2)
    rwa [hC.continuousOn.image_Icc_of_monotoneOn hab.le (hMono.monotoneOn.mono hSub)] at h
  have hKt : K L = t :=
    (strip2G_wholeCone_seamChart hn1 (htv.trans hvb) le_rfl (htv.trans hvb).le hb hK
      (fun V => (hJ V).1)).1
  have hKv : K B = v :=
    (strip2G_wholeCone_seamChart hn1 (htv.trans hvb) htv.le hvb.le hb hK (fun V => (hJ V).1)).1
  have hJB : J B = outgoingJacobian n B :=
    (strip2G_wholeCone_seamChart hn1 (htv.trans hvb) htv.le hvb.le hb hK (fun V => (hJ V).1)).2
  have hχ0 := hDerive hL (Icc_subset_Icc le_rfl hV₀.le)
  rw [hKt] at hχ0
  let I := Ico t 0
  let χ := K ∘ b0Vchart n
  let χi := inverseOutgoingChart n ∘ Function.invFunOn K (Icc L 0)
  have hχ : IsIncrDiffeoOn 4 χ χi I (Ico t (K 0)) :=
    strip2G_originalNegativeConeChart hn1 ht hKt hχ0
  have hK0 : K 0 ≤ X := hX ▸ hMono.monotoneOn ⟨hL.le,hV₀.le⟩ ⟨hL.le.trans hV₀.le,le_rfl⟩ hV₀.le
  have hI : Ico t (K 0) ⊆ Icc t X := fun _ h => ⟨h.1,h.2.le.trans hK0⟩
  obtain ⟨hDS,hDC,_⟩ := strip2G_mixedConeChart d hu hχ hI
  have hEq : EqOn χ id (Icc t b) := fun x hx =>
    (strip2G_wholeCone_seamChart hn1 (htv.trans hvb) hx.1 hx.2 hb hK (fun V => (hJ V).1)).1
  have hDχ (x : ℝ) (hx : x ∈ Icc t b) : derivWithin χ I x = 1 := by
    have hxI : x ∈ I := ⟨hx.1,hx.2.trans_lt hb⟩
    exact (uniqueDiffOn_Icc (htv.trans hvb) x hx).eq_deriv _
      ((hχ.hasDerivWithinAt (by norm_num) hxI).mono fun _ hy => ⟨hy.1,hy.2.trans_lt hb⟩)
      ((hasDerivAt_id x).hasDerivWithinAt.congr (fun _ hy => hEq hy) (hEq hx))
  obtain ⟨hPaper,hOrigin⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu0 hV₀ hBG
  have hM (x : ℝ) (hx : x ∈ I) : b0Vchart n x ∈ Icc L V₀ :=
    ⟨(b0Vchart_le_iff hn1 ht hx.2).2 hx.1,(b0Vchart_neg hx.2).le.trans hV₀.le⟩
  have hD0 (x : ℝ) (hx : x ∈ I) : (t,x) ∈ b0D uIn := ⟨hu.le,hx.1,hx.2⟩
  have hOO := hOrigin.2 (t,t) (hD0 t ⟨le_rfl,ht⟩) rfl
  have htX : t ≤ X := by
    rw [← hX,← hKt]
    exact hMono.monotoneOn ⟨le_rfl,hL.le.trans hV₀.le⟩ ⟨hL.le.trans hV₀.le,le_rfl⟩
      (hL.le.trans hV₀.le)
  have hDD := hCenter.2 (t,t) (d.contains (Or.inr ⟨rfl,le_rfl,htX⟩)) rfl
  let D : NonCollapsingInteriorData t eps Λ :=
    { domain := b0D uIn
      domainEps := (Icc uIn t ×ˢ I) ∩ (fun p : ℝ × ℝ => (p.1,χ p.2)) ⁻¹' d.domain
      OmegaSq := paperLapse n Ω
      OmegaEpsSq := fun p => d.lapse (p.1,χ p.2)*derivWithin χ I p.2
      radius := r ∘ toUV n
      radiusEps := fun p => d.radius (p.1,χ p.2)
      phi := φ ∘ toUV n
      phiEps := fun p => d.scalar (p.1,χ p.2)
      ha := ht
      solution := hPaper 3 (by norm_num)
      solutionEps := hDS
      cone := hD0
      coneEps := hDC
      radius_data := fun x hx => (hTrace _ (hM x hx)).1
      scalar_data := fun x hx => (hTrace _ (hM x hx)).2
      dRadius_pos := fun x hx => (by norm_num : 0 < (1/2:ℝ)).trans_le
        ((B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ hu0 hV₀ hBG _ (hD0 x hx)).2.1)
      Omega_vertex := hOO.2.2.2.2.1
      OmegaEps_vertex := by rw [show χ t = t from hEq ⟨le_rfl,(htv.trans hvb).le⟩,
          hDχ t ⟨le_rfl,(htv.trans hvb).le⟩,hDD.2.2.2.2.1,mul_one]
      dRadius_vertex := hOO.1 }
  have hχB := hDerive hB₀ (Icc_subset_Icc hLB.le le_rfl)
  have hI' : Icc (K B) (K V₀) ⊆ Icc t X := fun _ h => ⟨htv.le.trans (hKv ▸ h.1),hX ▸ h.2⟩
  obtain ⟨hES,hEC,_⟩ := strip2G_mixedConeChart d hu hχB hI'
  have hCone (V : ℝ) (hV : V ∈ Icc B V₀) : (t,V) ∈ b0P n uIn V₀ :=
    ⟨hu.le,ht,hLB.le.trans hV.1,hV.2⟩
  have hInv (V : ℝ) (hV : V < 0) : b0Vchart n (inverseOutgoingChart n V) = V := by
    rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hV]
  have hIv : inverseOutgoingChart n B = v := bnc01_power_inverse hn1 (hvb.trans hb)
  have hPos := (nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ hu0 hV₀ hBG hExt
    ⟨hu.le,ht⟩ hB (hIv.symm ▸ htv)).2.2.2.2.2.1
  let F : ExteriorSolutionFields t eps Λ B V₀ :=
    { domain := b0P n uIn V₀
      domainEps := (Icc uIn t ×ˢ Icc B V₀) ∩ (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain
      OmegaSq := Ω
      OmegaEpsSq := fun p => d.lapse (p.1,K p.2)*derivWithin K (Icc B V₀) p.2
      radius := r
      radiusEps := fun p => d.radius (p.1,K p.2)
      phi := φ
      phiEps := fun p => d.scalar (p.1,K p.2)
      hVCV0 := hB₀
      solution := hBG.1
      solutionEps := hES
      cone := hCone
      coneEps := hEC
      radius_data := fun V hV => (hTrace V ⟨hLB.le.trans hV.1,hV.2⟩).1
      scalar_data := fun V hV => (hTrace V ⟨hLB.le.trans hV.1,hV.2⟩).2
      dRadius_pos := fun V hV => by
        have h := (hasDerivWithinAt_vslice
          (hBG.1.2.2.2.1.differentiableOn (by norm_num) _ (hCone V hV)) hCone).derivWithin
          (uniqueDiffOn_Icc hB₀ V hV)
        rw [← h]
        exact hPos V hV }
  have hJwithin (V : ℝ) (hV : V ∈ Icc B V₀) : derivWithin K (Icc B V₀) V = J V :=
    (hJ V).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hB₀ V hV)
  have hO : Ω (t,B) = outgoingJacobian n B * D.OmegaSq (t,inverseOutgoingChart n B) := by
    change Ω (t,B) = outgoingJacobian n B * paperLapse n Ω (t,inverseOutgoingChart n B)
    rw [hIv,show paperLapse n Ω (t,v) = Ω (t,B)/(2*(n:ℝ)*|B|^(2*(n:ℝ)-1)) from rfl,
      outgoingJacobian_sourceFormula n hB]
    have hp : ((2*n-1 : ℕ) : ℝ) = 2*(n:ℝ)-1 := by
      rw [Nat.cast_sub (by omega),Nat.cast_mul]; norm_num
    rw [hp]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hNZ : 2*(n:ℝ)*|B|^(2*(n:ℝ)-1) ≠ 0 :=
      (mul_pos (mul_pos (by norm_num) hn0)
        (Real.rpow_pos_of_pos (abs_pos.mpr hB.ne) _)).ne'
    rw [mul_comm (2*(n:ℝ)*|B|^(2*(n:ℝ)-1)),div_mul_cancel₀ _ hNZ]
  have hOE : F.OmegaEpsSq (t,B) =
      outgoingJacobian n B * D.OmegaEpsSq (t,inverseOutgoingChart n B) := by
    change d.lapse (t,K B)*derivWithin K (Icc B V₀) B =
      outgoingJacobian n B * (d.lapse (t,χ (inverseOutgoingChart n B)) *
        derivWithin χ I (inverseOutgoingChart n B))
    rw [hIv,hJwithin B ⟨le_rfl,hB₀.le⟩,hJB,hKv,hEq ⟨htv.le,hvb.le⟩,
      hDχ v ⟨htv.le,hvb.le⟩,mul_one,mul_comm,id_eq]
  let E₀ := NonCollapsingExteriorData.of_sourceCharts D F n hn1 hB
    (hIv.symm ▸ show v ∈ Ico t 0 from ⟨htv.le,hvb.trans hb⟩)
    (fun V _ hV => by change r (t,V) = r (t,b0Vchart n (inverseOutgoingChart n V)); rw [hInv V hV])
    hO hOE
  have hFields {z : ℝ} (hz : z = v) (E : NonCollapsingExteriorData D z B V₀)
      (hField : E.toExteriorSolutionFields = F) :
      ∃ E' : NonCollapsingExteriorData D v B V₀,
        E'.domain = b0P n uIn V₀ ∧ E'.OmegaSq = Ω ∧ E'.radius = r ∧ E'.phi = φ ∧
        E'.domainEps = (Icc uIn t ×ˢ Icc B V₀) ∩ (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain ∧
        E'.radiusEps = (fun p => d.radius (p.1,K p.2)) ∧
        E'.phiEps = (fun p => d.scalar (p.1,K p.2)) ∧
        (∀ p ∈ E'.domainEps, E'.OmegaEpsSq p = d.lapse (p.1,K p.2)*J p.2) := by
    subst z
    have hDom := congrArg ExteriorSolutionFields.domainEps hField
    have hLapse := congrArg ExteriorSolutionFields.OmegaEpsSq hField
    refine ⟨E,congrArg ExteriorSolutionFields.domain hField,
      congrArg ExteriorSolutionFields.OmegaSq hField,congrArg ExteriorSolutionFields.radius hField,
      congrArg ExteriorSolutionFields.phi hField,hDom,
      congrArg ExteriorSolutionFields.radiusEps hField,congrArg ExteriorSolutionFields.phiEps hField,?_⟩
    intro p hp
    rw [hDom] at hp
    rw [hLapse]
    exact congrArg _ (hJwithin p.2 hp.1.2)
  obtain ⟨E,h1,h2,h3,h4,h5,h6,h7,h8⟩ := hFields hIv E₀ rfl
  exact ⟨D,E,rfl,rfl,rfl,rfl,h1,h2,h3,h4,h5,h6,h7,h8⟩

end CriticalCollapse.Prio12
