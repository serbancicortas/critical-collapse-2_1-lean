module

public import CriticalCollapse.Proofs.RrChainA.ThirdLapseForcingSource
public import CriticalCollapse.Proofs.Ext.SchwarzPeano

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact RiEps NCData Elem GammaCe MiscBGB Ri211 Ria279 Rrx294 Rij276

/-- The interior part of R63B-4 K6c. A C3 field whose wave source is C2
has the stated fourth-order incoming derivative of its third outgoing
jet, in the classical slice sense. Only the mixed jet is differentiated
at fourth order. -/
theorem r63b4_fourthMixedInterior
    {G : Set (ℝ × ℝ)} {L : ℝ × ℝ → ℝ}
    (hG : UniqueDiffOn ℝ G) (hL : ContDiffOn ℝ 3 L G)
    (hWave : ContDiffOn ℝ 2 (partialU G (partialV G L)) G)
    {p : ℝ × ℝ} (hp : p ∈ interior G) :
    let K := partialV G (partialV G (partialU G (partialV G L)))
    HasDerivAt (fun u => partialV G (partialV G (partialV G L)) (u,p.2)) (K p) p.1 := by
  intro K
  let g := partialV G (partialV G L)
  let H := partialV G (partialU G (partialV G L))
  have hv : ContDiffOn ℝ 2 (partialV G L) G := contDiffOn_partialV hL hG
  have hg : ContDiffOn ℝ 1 g G := contDiffOn_partialV hv hG
  have hH : ContDiffOn ℝ 1 H G := contDiffOn_partialV hWave hG
  have hK : ContinuousOn K G :=
    (contDiffOn_partialV (n := 0) hH hG).continuousOn
  have hEq (q : ℝ × ℝ) (hq : q ∈ interior G) : partialU G g q = H q :=
    partialU_partialV_comm hv hG (interior_subset hq) (subset_closure hq)
  have diff {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f G) {q : ℝ × ℝ}
      (hq : q ∈ interior G) : HasFDerivAt f (fderivWithin ℝ f G q) q :=
    ((hf.differentiableOn (by norm_num)) q (interior_subset hq)).hasFDerivWithinAt.hasFDerivAt
      (mem_interior_iff_mem_nhds.mp hq)
  refine Ext.schwarzPeano_open isOpen_interior (f := g) (fx := H)
    (fy := partialV G g) (fyx := K) ?_ ?_ ?_ hp ?_
  · intro q hq
    rw [← hEq q hq]
    exact (diff hg hq).comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  · intro q hq
    exact (diff hg hq).comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  · intro q hq
    exact (diff hH hq).comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  · exact (hK p (interior_subset hp)).continuousAt (mem_interior_iff_mem_nhds.mp hp)

/-- R63B-4 K6c on the interior of the prescribed epsilon development.
The incoming derivative of the third outgoing lapse jet exists and satisfies
the source majorant there. -/
theorem r63b4_thirdLapseInterior_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ interior G,
        let L := logLapseError D.OmegaEpsSq ce
        ∃ m : ℝ,
          HasDerivAt (fun u => partialV G (partialV G (partialV G L)) (u,p.2)) m p.1 ∧
          |m| ≤ B*(|p.1|/|p.2|)^(ce^2)/|p.2|^2 := by
  obtain ⟨B,hB,U,hU,e,he,hecap,HB⟩ := r63b4_thirdLapseForcing_source hn hΛ
  refine ⟨B,hB,U,hU,e,he,hecap,?_⟩
  intro c hc uIn hu huCut eps heps heCut hi a G ce
  obtain ⟨D,hDB,hDG,hDBc,hd,hcone,HR⟩ := HB c hc uIn hu huCut eps heps heCut hi
  change D.domainEps = G at hDG
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := heCut.le.trans (hecap.trans
    ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)])))
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ heps.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce (uEps_neg heps)).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have hg := Model2.isDoubleNullSolution_mono (garfExact_solution ce 3 (by norm_num)) hG0 hs.2.1
  let L := logLapseError D.OmegaEpsSq ce
  have hL : ContDiffOn ℝ 3 L G :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      (hg.2.2.1.log (fun q hq => (hg.2.2.2.2.2.1 q hq).ne'))
  have hUφ := contDiffOn_partialU (n := 2) hs.2.2.2.2.1 hs.2.1
  have hVφ := contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hs.2.1
  have hUg := contDiffOn_partialU (n := 2) hg.2.2.2.2.1 hs.2.1
  have hVg := contDiffOn_partialV (n := 2) hg.2.2.2.2.1 hs.2.1
  have hWave : ContDiffOn ℝ 2 (partialU G (partialV G L)) G :=
    (((hUφ.mul hVφ).sub (hUg.mul hVg)).neg.add
      (contDiffOn_const.mul (hs.2.2.1.of_le (by norm_num)))).congr
      (fun q hq => rrF1L1_firstJetForcing (LocRi191.gtContU_solution_two hs)
        (LocRi191.gtContU_solution_two hg) hq)
  refine ⟨D,hDB,hDG,hDBc,hd,hcone,?_⟩
  intro p hp _
  exact ⟨_,r63b4_fourthMixedInterior hs.2.1 hL hWave hp,HR p (interior_subset hp)⟩

end CriticalCollapse.RrChainA
