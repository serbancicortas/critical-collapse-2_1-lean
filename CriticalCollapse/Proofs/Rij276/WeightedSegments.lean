module

public import CriticalCollapse.Proofs.Rij276.CentreWeighted
public import CriticalCollapse.Proofs.Rij276.WeightedWave
public import CriticalCollapse.Proofs.Rij276.SourceGeometry
public import CriticalCollapse.Proofs.Rij276.C0

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact DoubleNull CentreExt

/-- Graph node RR-63A-C1, centre endpoint justification for clause 6.4
(RR-63A-CLOSE L194,L216–222): the actual first weighted derivatives
are continuous on both closed null segments and vanish at their centre
endpoints. The C0 bound controls the quotient f/sqrt(r), including on
the initial edge; no global smoothness premise is imposed. -/
theorem rr63aC1_weightedSegments {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn,
      ContinuousOn (fun s => partialV (regionK (c^2) K uIn) (weightedScalar r φ c) (s,p.2)) (Icc p.1 p.2) ∧
      ContinuousOn (fun t => partialU (regionK (c^2) K uIn) (weightedScalar r φ c) (p.1,t)) (Icc p.1 p.2) ∧
      partialV (regionK (c^2) K uIn) (weightedScalar r φ c) (p.2,p.2) = 0 ∧
      partialU (regionK (c^2) K uIn) (weightedScalar r φ c) (p.1,p.1) = 0 := by
  let D := regionK (c^2) K uIn
  let f := fun q => φ q-phi c q
  let δ := (1-c^2)*(3+2*c^2)/2
  let A := 2*Real.sqrt (energyConstant Λ (c^2) K)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    ((((garfExact_smooth c).2.of_le (by norm_num)) : ContDiffOn ℝ 2 (phi c) D0).mono (regionK_subset_D0 hK))
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hgeom := rr63aC1_source_geometry hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hz (q : ℝ × ℝ) (hq : q ∈ D) (hrq : r q = 0) : f q = 0 := by
    have he := (hdata.1 q hq).2.1 hrq
    have eq : q = (q.1,q.1) := Prod.ext rfl he.symm
    have htrace := (hcentre q.1 (by rwa [← eq])).2.2.2
    change φ q-phi c q = 0
    rw [eq,htrace,(garfExact_centre c q.1 hq.2.1).2.2.2.1]
    simp only [phiCenterLog,sub_self]
  have hU (q : ℝ × ℝ) (hq : q ∈ D) :=
    sqrtProduct_partialU hs.2.1 (hr.of_le (by norm_num)) (hf.of_le (by norm_num)) hq (hz q hq)
  have hV (q : ℝ × ℝ) (hq : q ∈ D) :=
    sqrtProduct_partialV hs.2.1 (hr.of_le (by norm_num)) (hf.of_le (by norm_num)) hq (hz q hq)
  intro p hp
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hbd (q : ℝ × ℝ) (hq : q ∈ centreTriangle p.1 p.2) : |f q| ≤ (A*|p.1|^δ)*r q := by
    have hqD := htri hq
    have hu : q.1 < 0 := hqD.2.1
    have hpow : |q.1|^δ ≤ |p.1|^δ := Real.rpow_le_rpow (abs_nonneg _) (by
      rw [abs_of_neg hu,abs_of_neg hp.2.1]; linarith only [hq.1]) hδ
    have hh := (rr63aC1_c0 hΛ hc hc1 hK huIn hcut hs hpos hcentre q hqD).2
    have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA (hgeom q hqD).1)
    change |f q| ≤ A*r q*|q.1|^δ at hh
    nlinarith only [hh,hm]
  have hsegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := htri ⟨le_rfl,ht.1,ht.2⟩
  have hsegU (s : ℝ) (hs' : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨hs'.1,hs'.2,le_rfl⟩
  have hrc := hr.continuousOn
  have hfc := hf.continuousOn
  have hruc := (contDiffOn_partialU (n := 1) hr hs.2.1).continuousOn
  have hrvc := (contDiffOn_partialV (n := 1) hr hs.2.1).continuousOn
  have hfuc := (contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn
  have hfvc := (contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn
  have hcv := sqrtProduct_expr_continuousOn (hrc.comp (by fun_prop) hsegU)
    (hfc.comp (by fun_prop) hsegU) (hrvc.comp (by fun_prop) hsegU) (hfvc.comp (by fun_prop) hsegU)
    (show 0 ≤ A*|p.1|^δ by positivity) (by norm_num : (0:ℝ)≤3/4)
    (fun s ht => (hgeom _ (hsegU s ht)).1)
    (fun s ht => hbd (s,p.2) ⟨ht.1,ht.2,le_rfl⟩)
    (fun s ht => (hgeom _ (hsegU s ht)).2.2.2.2.1)
  have hcu := sqrtProduct_expr_continuousOn (hrc.comp (by fun_prop) hsegV)
    (hfc.comp (by fun_prop) hsegV) (hruc.comp (by fun_prop) hsegV) (hfuc.comp (by fun_prop) hsegV)
    (show 0 ≤ A*|p.1|^δ by positivity) (by norm_num : (0:ℝ)≤3/4)
    (fun t ht => (hgeom _ (hsegV t ht)).1)
    (fun t ht => hbd (p.1,t) ⟨le_rfl,ht.1,ht.2⟩)
    (fun t ht => (hgeom _ (hsegV t ht)).2.2.2.1)
  refine ⟨hcv.congr (fun s ht => hV (s,p.2) (hsegU s ht)),
    hcu.congr (fun t ht => hU (p.1,t) (hsegV t ht)),?_,?_⟩
  · rw [show partialV D (weightedScalar r φ c) (p.2,p.2) = _ from hV (p.2,p.2) (hsegU p.2 ⟨hp.2.2.1,le_rfl⟩)]
    simp only [(hcentre p.2 (hsegU p.2 ⟨hp.2.2.1,le_rfl⟩)).1,Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero]
  · rw [show partialU D (weightedScalar r φ c) (p.1,p.1) = _ from hU (p.1,p.1) (hsegV p.1 ⟨le_rfl,hp.2.2.1⟩)]
    simp only [(hcentre p.1 (hsegV p.1 ⟨le_rfl,hp.2.2.1⟩)).1,Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero]

end CriticalCollapse.Rij276
