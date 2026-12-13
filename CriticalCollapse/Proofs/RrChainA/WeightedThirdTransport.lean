module

public import CriticalCollapse.Proofs.Ria279.C3PhiSourceRectangleSix
public import CriticalCollapse.Proofs.Ria279.C3PhiBulkFive
public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport
public import Mathlib.Topology.TietzeExtension

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Ria279 Rij276 Ri211 Elem

private theorem weightedRectangleTransportUpper {G : Set (ℝ × ℝ)} {L Q : ℝ × ℝ → ℝ}
    {u a b v : ℝ} (hua : u ≤ a) (hbv : b < v) (hG : UniqueDiffOn ℝ G)
    (hL : ContDiffOn ℝ 1 L G) (hQ : ContDiffOn ℝ 1 Q G)
    (hRect : Icc u a ×ˢ Icc b v ⊆ G) (hEq : EqOn (partialU G L) Q G) :
    partialV G L (a,v)-partialV G L (u,v) = ∫ s in u..a, partialV G Q (s,v) := by
  let R := Icc u a ×ˢ Icc b v
  have hR : IsClosed R := isClosed_Icc.prod isClosed_Icc
  have hCont := (contDiffOn_partialV (n := 0) hQ hG).continuousOn.mono hRect
  let f : C(R,ℝ) := ⟨fun p => partialV G Q p.1,continuousOn_iff_continuous_domRestrict.mp hCont⟩
  obtain ⟨g,hg⟩ := f.exists_restrict_eq hR
  have hEqg (p : ℝ × ℝ) (hp : p ∈ R) : g p = partialV G Q p :=
    congrArg (fun k : C(R,ℝ) => k ⟨p,hp⟩) hg
  let lhs := fun t => partialV G L (a,t)-partialV G L (u,t)
  let rhs := fun t => ∫ s in u..a, g (s,t)
  have hLcont := (contDiffOn_partialV (n := 0) hL hG).continuousOn
  have hLhs : ContinuousOn lhs (Icc b v) :=
    (hLcont.comp (by fun_prop) (fun t ht => hRect ⟨⟨hua,le_rfl⟩,ht⟩)).sub
      (hLcont.comp (by fun_prop) (fun t ht => hRect ⟨⟨le_rfl,hua⟩,ht⟩))
  have hRhs : ContinuousOn rhs (Icc b v) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by fun_prop) (continuous_const : Continuous (fun _ : ℝ => a))).continuousOn
  have hInt (t : ℝ) (ht : t ∈ Icc b v) :
      rhs t = ∫ s in u..a, partialV G Q (s,t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hua]
    exact fun s hs => hEqg (s,t) ⟨hs,ht⟩
  have hInner : EqOn lhs rhs (Ioo b v) := fun t ht =>
    (ribLapse2_rectangle_transport hua ht.1 ht.2 hG hL hQ hRect hEq).trans
      (hInt t ⟨ht.1.le,ht.2.le⟩).symm
  have hc : Icc b v ⊆ closure (Ioo b v) := by rw [closure_Ioo hbv.ne]
  exact (Set.EqOn.of_subset_closure hInner hLhs hRhs Ioo_subset_Icc_self hc ⟨hbv.le,le_rfl⟩).trans
    (hInt v ⟨hbv.le,le_rfl⟩)

/-- R63B-4 K6b, exact third weighted wave transport on the closed
above-seam rectangle. The differentiated source is in wave order, so
the prescribed solution only needs its C3 scalar regularity. -/
theorem r63b4_weightedThirdTransport {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (he : 0 < eps) (hce : cEps c eps ≠ 0)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let w := weightedScalar r φ ce
    let J := partialV G (partialV G (partialV G w))
    let Q := partialV G (partialV G (partialU G (partialV G w)))
    IsDoubleNullSolution 3 Λ G Ω r φ →
    HasCenterData G (phiCenterLog ce) Ω r φ →
    G ⊆ closure (interior G) →
    ∀ p ∈ G, a < p.2 →
      ContinuousOn (fun s => Q (s,p.2)) (Icc p.1 a) ∧
      J (a,p.2)-J p = ∫ s in p.1..a, Q (s,p.2) := by
  intro a G ce w J Q hs hd hClose p hp hAbove
  let O := {q : ℝ × ℝ | q.1 < q.2}
  let E := G ∩ O
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hEG : E ⊆ G := inter_subset_left
  have hE : UniqueDiffOn ℝ E := hs.2.1.inter hO
  have hSol := Model2.isDoubleNullSolution_mono (LocRi191.gtContU_solution_two hs) hEG hE
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce (uEps_neg he)).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have hPos (q : ℝ × ℝ) (hq : q ∈ E) : 0 < r q := by
    obtain ⟨hh,heq⟩ := hd.1 q hq.1
    exact lt_of_le_of_ne hh (fun hz => hq.2.ne (heq.mp hz.symm))
  have hw : ContDiffOn ℝ 3 w E :=
    ((hs.2.2.2.1.of_le (by norm_num)).mono hEG).sqrt (fun q hq => (hPos q hq).ne') |>.mul
      ((hs.2.2.2.2.1.mono hEG).sub
        (((garfExact_smooth ce).2.of_le (by norm_num)).mono (hEG.trans hG0)))
  have hWave : ContDiffOn ℝ 2 (partialU E (partialV E w)) E :=
    ribC3phi_waveRegular6 (c := ce) hSol (hEG.trans hG0) (fun _ hq => hq.2) hPos
  have hwv := contDiffOn_partialV (n := 2) hw hE
  have hwvv := contDiffOn_partialV (n := 1) hwv hE
  have hWv := contDiffOn_partialV (n := 1) hWave hE
  have hEC := closureInterior_inter_open6 hO hClose
  have hComm : EqOn (partialU E (partialV E (partialV E w)))
      (partialV E (partialU E (partialV E w))) E :=
    fun q hq => partialU_partialV_comm hwv hE hq (hEC q hq)
  let b := (a+p.2)/2
  have hbv : b < p.2 := by dsimp [b]; linarith only [hAbove]
  have hab : a < b := by dsimp [b]; linarith only [hAbove]
  obtain ⟨_,hSeg⟩ := rrP_outgoingTransportSegment hΛ hce (uEps_neg he) hp hAbove.le
  have hRect : Icc p.1 a ×ˢ Icc b p.2 ⊆ E := by
    intro q hq
    have hh := hSeg q.1 hq.1
    have hlt := hq.1.2.trans_lt (hab.trans_le hq.2.1)
    exact ⟨⟨hh.1,hh.2.1,hlt.le,hq.2.2.trans hh.2.2.2⟩,hlt⟩
  have hTr := weightedRectangleTransportUpper hp.2.1 hbv hE hwvv hWv hRect hComm
  have hVE : EqOn (partialV E w) (partialV G w) E :=
    fun _ hq => (partials_inter_open6 hO hq.2 w).2
  have hWaveE : EqOn (partialU E (partialV E w)) (partialU G (partialV G w)) E := by
    intro q hq
    rw [partialU_congr hVE hq,(partials_inter_open6 hO hq.2 _).1]
  have hWV : EqOn (partialV E (partialU E (partialV E w)))
      (partialV G (partialU G (partialV G w))) E := by
    intro q hq
    rw [partialV_congr hWaveE hq,(partials_inter_open6 hO hq.2 _).2]
  have hWVV : EqOn (partialV E (partialV E (partialU E (partialV E w)))) Q E := by
    intro q hq
    rw [partialV_congr hWV hq,(partials_inter_open6 hO hq.2 _).2]
  have hJE := iteratedV_inter_open6 (D := G) hO w 3
  have hpa := hRect (show (a,p.2) ∈ Icc p.1 a ×ˢ Icc b p.2 from
    ⟨⟨hp.2.1,le_rfl⟩,⟨hbv.le,le_rfl⟩⟩)
  have hpp := hRect (show p ∈ Icc p.1 a ×ˢ Icc b p.2 from
    ⟨⟨le_rfl,hp.2.1⟩,⟨hbv.le,le_rfl⟩⟩)
  have ea := hJE hpa
  have ep := hJE hpp
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at ea ep
  rw [ea,ep] at hTr
  have hCont := (contDiffOn_partialV (n := 0) hWv hE).continuousOn
  have hSegE : MapsTo (fun s : ℝ => (s,p.2)) (Icc p.1 a) E :=
    fun _ hs' => hRect ⟨hs',⟨hbv.le,le_rfl⟩⟩
  refine ⟨(hCont.comp (by fun_prop) hSegE).congr (fun _ hs' => (hWVV (hSegE hs')).symm),?_⟩
  refine hTr.trans (intervalIntegral.integral_congr ?_)
  intro s hs'
  rw [uIcc_of_le hp.2.1] at hs'
  exact hWVV (hRect ⟨hs',⟨hbv.le,le_rfl⟩⟩)

/-- K6b, integral majorant on the above-seam incoming segment,
truncated before the centre. The kernel integral over the full segment
provides a uniform bound as the seam approaches the centre. -/
theorem r63b4_weightedThirdIncomingBound {g r : ℝ → ℝ} {u a v R C T : ℝ}
    (hua : u ≤ a) (hay : a < v) (hR : 0 ≤ R) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc u a)) (hgap : v-u ≤ 4*R)
    (hr : ∀ s ∈ Ioo u a, (v-s)/4 ≤ r s)
    (hbound : ∀ s ∈ Ioo u a, |g s| ≤ C*T/Real.sqrt (r s)) :
    |∫ s in u..a, g s| ≤ 8*C*Real.sqrt R*T := by
  let kernel := fun s => (2*C*T)*(v-s)^(-(1:ℝ)/2)
  have huv := hua.trans hay.le
  have hk := (incoming_sqrt_kernel u v).1.const_mul (2*C*T)
  have hka : IntervalIntegrable kernel volume u a := by
    apply hk.mono_set
    rw [uIcc_of_le hua,uIcc_of_le huv]
    exact Icc_subset_Icc le_rfl hay.le
  have hgi : IntervalIntegrable g volume u a := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hua] using hg
  have hgi' : IntervalIntegrable (fun s => |g s|) volume u a := by
    simpa only [Real.norm_eq_abs] using hgi.norm
  have hmon := intervalIntegral.integral_mono_on_of_le_Ioo hua hgi' hka (by
    intro s hs
    have hKernel := inverse_sqrt_radius_bound (sub_pos.mpr (hs.2.trans hay)) (hr s hs)
    calc
      _ ≤ C*T/Real.sqrt (r s) := hbound s hs
      _ = (C*T)*(1/Real.sqrt (r s)) := by ring
      _ ≤ (C*T)*(2*(v-s)^(-(1:ℝ)/2)) := mul_le_mul_of_nonneg_left hKernel (mul_nonneg hC hT)
      _ = _ := by dsimp only [kernel]; ring)
  have hkNonneg : 0 ≤ᵐ[volume.restrict (Ioc u v)] kernel :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs =>
      mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
  have hkInt := intervalIntegral.integral_mono_interval le_rfl hua hay.le hkNonneg hk
  have hkVal : (∫ s in u..v, kernel s) = 4*C*T*Real.sqrt (v-u) := by
    dsimp only [kernel]
    rw [intervalIntegral.integral_const_mul,(incoming_sqrt_kernel u v).2]
    ring
  have hS : Real.sqrt (v-u) ≤ 2*Real.sqrt R := by
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr huv),Real.sq_sqrt hR,hgap,
      Real.sqrt_nonneg (v-u),Real.sqrt_nonneg R]
  calc
    _ ≤ ∫ s in u..a, |g s| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) hua)
    _ ≤ ∫ s in u..a, kernel s := hmon
    _ ≤ ∫ s in u..v, kernel s := hkInt
    _ = 4*C*T*Real.sqrt (v-u) := hkVal
    _ ≤ (4*C*T)*(2*Real.sqrt R) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

end CriticalCollapse.RrChainA
