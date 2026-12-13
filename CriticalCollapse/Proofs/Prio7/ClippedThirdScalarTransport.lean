module

public import CriticalCollapse.Proofs.Ria279.C3PhiSourceRectangleSix
public import CriticalCollapse.Proofs.Ria279.C3PhiSourceContinuousSix
public import CriticalCollapse.Proofs.Ria279.C3PhiBulkFive
public import Mathlib.Topology.TietzeExtension

@[expose] public section
namespace CriticalCollapse.Prio7
open Set MeasureTheory DoubleNull GarfExact Ria279 Rij276

/-- R63B-4 K6b (RR-63B-STEPS §5.2). Off the centre, the twice
commuted scalar transport extends to the top edge of an incoming
rectangle. This uses the within-domain wave order and C3 fields. -/
theorem r63b4_thirdScalarTransportAtEdge {G : Set (ℝ × ℝ)}
    {Λ c u a l v : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ G Ω r φ) (hG : G ⊆ D0)
    (hφ : ContDiffOn ℝ 3 φ G) (hCl : ∀ q ∈ G, q ∈ closure (interior G))
    (hPos : ∀ q ∈ G, q.1 < q.2 → 0 < r q)
    (hua : u ≤ a) (hal : a < l) (hlv : l < v)
    (hRect : Icc u a ×ˢ Icc l v ⊆ G) :
    let w := fun q => Real.sqrt (r q)*(φ q-phi c q)
    let g := partialV G (partialV G (partialV G w))
    let b := partialV G (partialV G (partialU G (partialV G w)))
    g (a,v)-g (u,v) = ∫ s in u..a, b (s,v) := by
  intro w g b
  let O := {q : ℝ × ℝ | q.1 < q.2}
  let E := G ∩ O
  let R := Icc u a ×ˢ Icc l v
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hRE : R ⊆ E := fun q hq => ⟨hRect hq,hq.1.2.trans_lt (hal.trans_le hq.2.1)⟩
  have hE : UniqueDiffOn ℝ E := hs.2.1.inter hO
  have hW : ContDiffOn ℝ 3 w E :=
    (((hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 3 r G).mono inter_subset_left).sqrt
      (fun q hq => (hPos q hq.1 hq.2).ne')).mul
      ((hφ.sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hG)).mono inter_subset_left)
  have hg : ContinuousOn g E := by
    have h₀ := (contDiffOn_partialV (n := 0)
      (contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hW hE) hE) hE).continuousOn
    apply h₀.congr
    intro q hq
    have h := iteratedV_inter_open6 (D := G) hO w 3 hq
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,g] using h.symm
  have hb : ContinuousOn b E := ribC3phi_waveSecond_continuous_off6 hs hG hPos
  let br : C(R,ℝ) := ⟨fun q => b q.1,continuousOn_iff_continuous_domRestrict.mp (hb.mono hRE)⟩
  obtain ⟨bext,hbext⟩ := br.exists_restrict_eq (isClosed_Icc.prod isClosed_Icc)
  have hEq (q : ℝ × ℝ) (hq : q ∈ R) : bext q = b q :=
    congrArg (fun f : C(R,ℝ) => f ⟨q,hq⟩) hbext
  let lhs := fun t => g (a,t)-g (u,t)
  let rhs := fun t => ∫ s in u..a, bext (s,t)
  have hL : ContinuousOn lhs (Icc l v) :=
    (hg.comp (by fun_prop) (fun t ht => hRE ⟨⟨hua,le_rfl⟩,ht⟩)).sub
      (hg.comp (by fun_prop) (fun t ht => hRE ⟨⟨le_rfl,hua⟩,ht⟩))
  have hR : ContinuousOn rhs (Icc l v) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by fun_prop) (continuous_const : Continuous (fun _ : ℝ => a))).continuousOn
  have hInt (t : ℝ) (ht : t ∈ Icc l v) : rhs t = ∫ s in u..a, b (s,t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hua]
    exact fun s hs => hEq (s,t) ⟨hs,ht⟩
  have hInner : EqOn lhs rhs (Ioo l v) := fun t ht =>
    (ribC3phi_source_rectangle6 (c := c) hs hG hφ hCl hPos hua hal ht.1 ht.2 hRect).trans
      (hInt t ⟨ht.1.le,ht.2.le⟩).symm
  have hClose : Icc l v ⊆ closure (Ioo l v) := by rw [closure_Ioo hlv.ne]
  exact (Set.EqOn.of_subset_closure hInner hL hR Ioo_subset_Icc_self hClose ⟨hlv.le,le_rfl⟩).trans
    (hInt v ⟨hlv.le,le_rfl⟩)

/-- R63B-4 K6b (RR-63B-STEPS §5.2). The above-seam third weighted
scalar estimate follows from the actual cone trace and the integrable
inverse-square-root bound for the twice commuted wave source. -/
theorem r63b4_thirdWeightedScalarAboveSeam {G : Set (ℝ × ℝ)}
    {Λ c u a l v C B : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ G Ω r φ) (hG : G ⊆ D0)
    (hφ : ContDiffOn ℝ 3 φ G) (hCl : ∀ q ∈ G, q ∈ closure (interior G))
    (hGeo : ∀ q ∈ G, (q.2-q.1)/4 ≤ r q)
    (hua : u ≤ a) (hal : a < l) (hlv : l < v)
    (hRect : Icc u a ×ˢ Icc l v ⊆ G) (hC : 0 ≤ C) :
    let T := |u|^(c^2+1)*|v|^(-c^2-2)
    let w := fun q => Real.sqrt (r q)*(φ q-phi c q)
    let g := partialV G (partialV G (partialV G w))
    let b := partialV G (partialV G (partialU G (partialV G w)))
    |g (a,v)| ≤ B*Real.sqrt (r (u,v))*T →
    (∀ q ∈ G, q.1 < q.2 → |b q| ≤ C*(r q)^(-(1:ℝ)/2)*|q.1|^(c^2+1)*|q.2|^(-c^2-2)) →
    |g (u,v)| ≤ (B+8*C)*Real.sqrt (r (u,v))*T := by
  intro T w g b hTrace hBound
  have hav := hal.trans hlv
  have huv := hua.trans_lt hav
  have hPos (q : ℝ × ℝ) (hq : q ∈ G) (hq' : q.1 < q.2) : 0 < r q :=
    (div_pos (sub_pos.mpr hq') (by norm_num : (0:ℝ) < 4)).trans_le (hGeo q hq)
  have hId := r63b4_thirdScalarTransportAtEdge (c := c) hs hG hφ hCl hPos hua hal hlv hRect
  let k := fun s : ℝ => (2*C*T)*(v-s)^(-(1:ℝ)/2)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hseg (s : ℝ) (ht : s ∈ Icc u a) : (s,v) ∈ G := hRect ⟨ht,hlv.le,le_rfl⟩
  have hgeo := hGeo (u,v) (hseg u ⟨le_rfl,hua⟩)
  have hneg := (hG (hseg u ⟨le_rfl,hua⟩)).2
  have hcont : ContinuousOn (fun s => b (s,v)) (Icc u a) :=
    (ribC3phi_waveSecond_continuous_off6 (c := c) hs hG hPos).comp (by fun_prop)
      (fun s ht => ⟨hseg s ht,ht.2.trans_lt hav⟩)
  have hK : IntervalIntegrable k volume u v := (incoming_sqrt_kernel u v).1.const_mul _
  have hkSub : uIcc u a ⊆ uIcc u v := by rw [uIcc_of_le hua,uIcc_of_le huv.le]; exact Icc_subset_Icc le_rfl hav.le
  have hPoint (s : ℝ) (ht : s ∈ Ioo u a) : |b (s,v)| ≤ k s := by
    have hst := ht.2.trans hav
    have hmem := hseg s ⟨ht.1.le,ht.2.le⟩
    have hu : |s| ≤ |u| := by
      rw [abs_of_neg (hst.trans hneg),abs_of_neg (huv.trans hneg)]
      exact neg_le_neg ht.1.le
    have hr := hPos _ hmem hst
    have hrad := inverse_sqrt_radius_bound (sub_pos.mpr hst) (hGeo _ hmem)
    have hw := Real.rpow_le_rpow (abs_nonneg s) hu (show 0 ≤ c^2+1 by positivity)
    have he : (r (s,v))^(-(1:ℝ)/2) = (Real.sqrt (r (s,v)))⁻¹ := by
      rw [show -(1:ℝ)/2 = -(1/2) by ring,Real.rpow_neg hr.le,← Real.sqrt_eq_rpow]
    calc
      _ ≤ C*(r (s,v))^(-(1:ℝ)/2)*|s|^(c^2+1)*|v|^(-c^2-2) := hBound _ hmem hst
      _ ≤ C*(r (s,v))^(-(1:ℝ)/2)*|u|^(c^2+1)*|v|^(-c^2-2) := by gcongr
      _ = C*T*(1/Real.sqrt (r (s,v))) := by rw [he]; dsimp only [T]; ring
      _ ≤ C*T*(2*(v-s)^(-(1:ℝ)/2)) := mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = k s := by dsimp only [k]; ring
  have hIntegral := intervalIntegral.integral_mono_on_of_le_Ioo hua
    (hcont.abs.intervalIntegrable_of_Icc hua) (hK.mono_set hkSub) hPoint
  have hIn := intervalIntegral.integral_mono_interval (le_refl u) hua hav.le
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => by
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))) hK
  have hKval : (∫ s in u..v, k s) = 4*C*T*Real.sqrt (v-u) := by
    rw [show k = (fun s => (2*C*T)*(v-s)^(-(1:ℝ)/2)) from rfl,
      intervalIntegral.integral_const_mul,(incoming_sqrt_kernel u v).2]
    ring
  have hS := Real.sqrt_le_sqrt (show v-u ≤ 4*r (u,v) by linarith only [hgeo])
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt (4:ℝ) = 2 by norm_num] at hS
  have hInt := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s => b (s,v)) hua)
  change g (a,v)-g (u,v) = _ at hId
  have hDiff : |g (u,v)-g (a,v)| ≤ 8*C*Real.sqrt (r (u,v))*T := by
    rw [abs_sub_comm,hId]
    simp only [Real.norm_eq_abs] at hInt
    calc
      _ ≤ ∫ s in u..v, k s := (hInt.trans hIntegral).trans hIn
      _ = _ := hKval
      _ ≤ (4*C*T)*(2*Real.sqrt (r (u,v))) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ |g (u,v)-g (a,v)|+|g (a,v)| := by
      simpa only [sub_add_cancel] using abs_add_le (g (u,v)-g (a,v)) (g (a,v))
    _ ≤ _ := (add_le_add hDiff hTrace).trans_eq (by ring)

end CriticalCollapse.Prio7
