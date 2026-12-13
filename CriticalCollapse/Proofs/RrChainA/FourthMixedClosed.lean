module

public import CriticalCollapse.Proofs.RrChainA.BoundaryMixedPartial
public import CriticalCollapse.Proofs.RrChainA.FourthLapseInterior
public import CriticalCollapse.Proofs.Ria279.C3PhiSourceRectangleSix
public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology DoubleNull GarfExact RiEps NCData Elem GammaCe MiscBGB Ri211 Ria279 Rrx294 Rij276

private theorem regionIMixedGeometry {uIn seam c Λ eps : ℝ}
    (hIn : uIn < seam) (hseam : seam < 0) (hΛ : Λ < 0) (hc : cEps c eps ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ regionIEps uIn seam c Λ eps) (hlt : p.1 < p.2) :
    Convex ℝ (regionIEps uIn seam c Λ eps) ∧
      (interior (regionIEps uIn seam c Λ eps)).Nonempty := by
  let G := regionIEps uIn seam c Λ eps
  let K := curveCoeffEps c Λ eps
  let d := (cEps c eps)^2
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have heq : G = regionK d K uIn ∩ {q | q.1 ≤ seam} := by
    ext q
    change (uIn ≤ q.1 ∧ q.1 ≤ seam ∧ q.1 ≤ q.2 ∧ q.2 ≤ vCurveEps c Λ eps q.1) ↔
      (uIn ≤ q.1 ∧ q.1 < 0 ∧ q.1 ≤ q.2 ∧ q.2 ≤ -(K*|q.1|^(d+2))) ∧ q.1 ≤ seam
    rw [rrP_curveFormula hc]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans_lt hseam,h.2.2.1,h.2.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2.1,h.1.2.2.2⟩⟩
  have hConv : Convex ℝ G := by
    rw [heq]
    exact (Riasm275.MetricBridge.convex_region (sq_nonneg _) hK.le).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ seam)
  let g := vCurveEps c Λ eps
  have hCont : Continuous g := by
    rw [show g = fun u => -(K*|u|^(d+2)) from funext (rrP_curveFormula hc)]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (show 0 ≤ d+2 by dsimp [d]; positivity)))).neg
  let t := (p.1+p.2)/2
  have ht1 : p.1 < t := by dsimp [t]; linarith only [hlt]
  have ht2 : t < g p.1 := (by dsimp [t]; linarith only [hlt] : t < p.2).trans_le hp.2.2.2
  have hNear : {w : ℝ | w < t ∧ t < g w} ∈ 𝓝 p.1 :=
    ((isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt continuous_const hCont)).mem_nhds ⟨ht1,ht2⟩
  have hcl : p.1 ∈ closure (Ioo uIn seam) := by
    rw [closure_Ioo hIn.ne]
    exact ⟨hp.1,hp.2.1⟩
  have : NeBot (nhdsWithin p.1 (Ioo uIn seam)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hh : ∀ᶠ w in nhdsWithin p.1 (Ioo uIn seam),
      w < t ∧ t < g w ∧ w ∈ Ioo uIn seam := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hNear,eventually_mem_nhdsWithin] with w hw hw'
    exact ⟨hw.1,hw.2,hw'⟩
  obtain ⟨w,hwt,htg,hw⟩ := hh.exists
  let O : Set (ℝ × ℝ) := {q | uIn < q.1 ∧ q.1 < seam ∧ q.1 < q.2 ∧ q.2 < g q.1}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd (hCont.comp continuous_fst))))
  have hsub : O ⊆ G := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  have hN : (interior G).Nonempty := ⟨(w,t),hO.subset_interior_iff.mpr hsub ⟨hw.1,hw.2,hwt,htg⟩⟩
  exact ⟨hConv,hN⟩

/-- The closed-region K6c estimate in manuscript derivative order. -/
theorem r63b4_fourthLapseClosed {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (heps : 0 < eps) (hce : cEps c eps ≠ 0) (hi : uIn < uEps eps)
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hDG : D.domainEps = regionIEps uIn (uEps eps) c Λ eps) :
    let G := regionIEps uIn (uEps eps) c Λ eps
    let L := logLapseError D.OmegaEpsSq (cEps c eps)
    ∀ p ∈ G, ∀ M : ℝ,
      |partialV G (partialV G (partialU G (partialV G L))) p| ≤ M →
      |partialU G (partialV G (partialV G (partialV G L))) p| ≤ M := by
  intro G L p hp M hM
  let ce := cEps c eps
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hDG
    rw [← hDG]
    exact D.solutionEps
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce (uEps_neg heps)).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  let t := (uEps eps+epsilonSeam c Λ eps)/2
  have ht : t ∈ Icc (uEps eps) (epsilonSeam c Λ eps) := by
    constructor <;> dsimp [t] <;> linarith [D.hab]
  have htG : (uEps eps,t) ∈ G := by
    change D.domainEps = G at hDG
    rw [← hDG]
    exact D.coneEps t ht
  obtain ⟨hConv,hInt⟩ := regionIMixedGeometry hi (uEps_neg heps) hΛ hce htG
    (by dsimp [t]; linarith [D.hab])
  have hg := Model2.isDoubleNullSolution_mono (garfExact_solution ce 3 (by norm_num)) hG0 hs.2.1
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
  exact boundaryMixedPartial_bound hConv hInt
    (contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1)
      (contDiffOn_partialV (n := 2) hL hs.2.1) hs.2.1) hs.2.1).continuousOn
    (fun q hq => r63b4_fourthMixedInterior hs.2.1 hL hWave hq) hp
    ((contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1)
      hWave hs.2.1) hs.2.1).continuousOn p hp) hM

/-- The closed off-centre K6a estimate in manuscript derivative order. -/
theorem r63b4_fourthScalarClosed {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (heps : 0 < eps) (hce : cEps c eps ≠ 0) (hi : uIn < uEps eps)
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hDG : D.domainEps = regionIEps uIn (uEps eps) c Λ eps)
    (hd : HasCenterData (regionIEps uIn (uEps eps) c Λ eps)
      (phiCenterLog (cEps c eps)) D.OmegaEpsSq D.radiusEps D.phiEps) :
    let G := regionIEps uIn (uEps eps) c Λ eps
    let w := weightedScalar D.radiusEps D.phiEps (cEps c eps)
    ∀ p ∈ G, p.1 < p.2 → ∀ M : ℝ,
      |partialV G (partialV G (partialU G (partialV G w))) p| ≤ M →
      |partialU G (partialV G (partialV G (partialV G w))) p| ≤ M := by
  intro G w p hp hpOff M hM
  let ce := cEps c eps
  let O := {q : ℝ × ℝ | q.1 < q.2}
  let E := G ∩ O
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hDG
    rw [← hDG]
    exact D.solutionEps
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce (uEps_neg heps)).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  obtain ⟨hConv,hIntG⟩ := regionIMixedGeometry hi (uEps_neg heps) hΛ hce hp hpOff
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hEG : E ⊆ G := inter_subset_left
  have hE := hs.2.1.inter hO
  have hsE := Model2.isDoubleNullSolution_mono (LocRi191.gtContU_solution_two hs) hEG hE
  have hE0 := hEG.trans hG0
  have hR (q : ℝ × ℝ) (hq : q ∈ E) : 0 < D.radiusEps q :=
    lt_of_le_of_ne (hd.1 q hq.1).1 (fun hz => hq.2.ne ((hd.1 q hq.1).2.mp hz.symm))
  have hw : ContDiffOn ℝ 3 w E :=
    (((hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 3 D.radiusEps G).mono hEG).sqrt (fun q hq => (hR q hq).ne')).mul
      ((hs.2.2.2.2.1.mono hEG).sub
        (((garfExact_smooth ce).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi ce) D0).mono hE0))
  have hWave := ribC3phi_waveRegular6 (c := ce) hsE hE0 (fun _ hq => hq.2) hR
  have extendV {f g : ℝ × ℝ → ℝ} (h : EqOn f g E) :
      EqOn (partialV E f) (partialV G g) E := by
    intro q hq
    rw [partialV_congr h hq,(partials_inter_open6 hO hq.2 _).2]
  have eV : EqOn (partialV E w) (partialV G w) E := extendV (fun _ _ => rfl)
  have eUV : EqOn (partialU E (partialV E w)) (partialU G (partialV G w)) E := by
    intro q hq
    rw [partialU_congr eV hq,(partials_inter_open6 hO hq.2 _).1]
  have eVVUV := extendV (extendV eUV)
  have eVVV := extendV (extendV eV)
  have hConvO : Convex ℝ O := by
    rw [show O = {q : ℝ × ℝ | q.1-q.2 < 0} from Set.ext (fun _ => sub_neg.symm)]
    exact convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ)-(LinearMap.snd ℝ ℝ ℝ)).isLinear 0
  have hConvE : Convex ℝ E := hConv.inter hConvO
  have hpE : p ∈ E := ⟨hp,hpOff⟩
  have hInt : (interior E).Nonempty := by
    have hpC := GT03.mem_closure_interior_of_convex hConv hIntG hp
    obtain ⟨q,hq,hqO⟩ := mem_closure_iff_nhds.mp hpC O (hO.mem_nhds hpOff)
    exact ⟨q,by rw [show E = G ∩ O from rfl,interior_inter,hO.interior_eq]; exact ⟨hqO,hq⟩⟩
  have hz : |partialU E (partialV E (partialV E (partialV E w))) p| ≤ M :=
    boundaryMixedPartial_bound hConvE hInt
      (contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1)
        (contDiffOn_partialV (n := 2) hw hE) hE) hE).continuousOn
      (fun q hq => r63b4_fourthMixedInterior hE hw hWave hq) hpE
      ((contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1)
        hWave hE) hE).continuousOn p hpE) (eVVUV hpE ▸ hM)
  rwa [partialU_congr eVVV hpE,(partials_inter_open6 hO hpOff _).1] at hz

end CriticalCollapse.RrChainA
