module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripVerticalGeometry
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 NCData MeasureTheory

/-- O2-BOOT (RR-O2 §6.3), continuous dependence of a moving-interval
integral, including intervals collapsed by the matching boundary.
Use an affine change to the unit interval as in RII-BC. -/
private theorem firstStrip_moving_integral {X : Type*} [TopologicalSpace X] {S : Set X}
    {a b : X → ℝ} {f : X → ℝ → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hf : Continuous (fun z : S × ℝ =>
      f z.1 (a z.1 + (b z.1 - a z.1) * max 0 (min 1 z.2)))) :
    ContinuousOn (fun p => ∫ t in a p..b p, f p t) S := by
  let F : S → ℝ → ℝ := fun p t => f p (a p + (b p - a p) * max 0 (min 1 t))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (show Continuous F.uncurry from hf) 0 1
  have hc := ((continuousOn_iff_continuous_domRestrict.1 hb).sub
    (continuousOn_iff_continuous_domRestrict.1 ha)).mul hi
  apply continuousOn_iff_continuous_domRestrict.2
  convert hc using 1
  funext p
  change (∫ t in a p..b p, f p t) = (b p - a p) * (∫ t in (0 : ℝ)..1, F p t)
  have hEq : (∫ t in (0 : ℝ)..1, F p t) =
      ∫ t in (0 : ℝ)..1, f p (a p + (b p - a p) * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
    simp only [F,min_eq_right ht'.2,max_eq_right ht'.1]
  rw [hEq]
  have h := intervalIntegral.smul_integral_comp_add_mul (f p)
    (a := (0 : ℝ)) (b := 1) (b p - a p) (a p)
  simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,add_sub_cancel] using h.symm

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2): affine interpolation stays
in its closed integration interval, including collapsed intervals. -/
private theorem firstStrip_affine_interval_mem {a b σ : ℝ} (hab : a ≤ b) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    a + (b - a) * σ ∈ Icc a b := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) hσ.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hσ.2)]

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2): all three moving source
integrals are continuous on a set closed under its curvilinear integration
regions. The proof includes the matching curve where the intervals collapse;
it requires neither a strict corner inequality nor an extension of the integrand. -/
private theorem firstStrip_curvilinear_integrals_continuous {S : Set (ℝ × ℝ)}
    {γ χ : ℝ → ℝ} (hγ : Continuous γ) (hχ : Continuous χ)
    (horder : ∀ p ∈ S, p.1 ≤ χ p.2)
    (hrow : ∀ p ∈ S, ∀ t ∈ Icc p.1 (χ p.2), γ t ≤ p.2)
    (hpast : ∀ p ∈ S, ∀ t ∈ Icc p.1 (χ p.2),
      ∀ W ∈ Icc (γ t) p.2, (t, W) ∈ S)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun p => ∫ W in γ p.1..p.2, f (p.1, W)) S ∧
    ContinuousOn (fun p => ∫ t in p.1..χ p.2, f (t, p.2)) S ∧
    ContinuousOn (fun p => ∫ t in p.1..χ p.2, ∫ W in γ t..p.2, f (t, W)) S := by
  let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcl : Continuous cl := by dsimp [cl]; fun_prop
  have hclI (x : ℝ) : cl x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hflux : ContinuousOn (fun p => ∫ W in γ p.1..p.2, f (p.1, W)) S := by
    apply firstStrip_moving_integral (hγ.comp continuous_fst).continuousOn continuousOn_snd
    apply hf.comp_continuous (by dsimp [cl]; fun_prop)
    intro z
    have ht : z.1.1.1 ∈ Icc z.1.1.1 (χ z.1.1.2) := ⟨le_rfl, horder z.1 z.1.property⟩
    exact hpast z.1 z.1.property z.1.1.1 ht _
      (firstStrip_affine_interval_mem (hrow z.1 z.1.property _ ht) (hclI z.2))
  have hincoming : ContinuousOn (fun p => ∫ t in p.1..χ p.2, f (t, p.2)) S := by
    apply firstStrip_moving_integral continuousOn_fst (hχ.comp continuous_snd).continuousOn
    apply hf.comp_continuous (by dsimp [cl]; fun_prop)
    intro z
    have ht := firstStrip_affine_interval_mem (horder z.1 z.1.property) (hclI z.2)
    exact hpast z.1 z.1.property _ ht z.1.1.2 ⟨hrow z.1 z.1.property _ ht, le_rfl⟩
  let t : S × ℝ → ℝ := fun z => z.1.1.1 + (χ z.1.1.2 - z.1.1.1) * cl z.2
  have ht : Continuous t := by unfold t; fun_prop
  have htI (z : S × ℝ) : t z ∈ Icc z.1.1.1 (χ z.1.1.2) :=
    firstStrip_affine_interval_mem (horder z.1 z.1.property) (hclI z.2)
  let F : (S × ℝ) → ℝ → ℝ := fun z σ =>
    f (t z, γ (t z) + (z.1.1.2 - γ (t z)) * cl σ)
  have hF : Continuous F.uncurry := by
    apply hf.comp_continuous (by fun_prop)
    intro z
    exact hpast z.1.1 z.1.1.property _ (htI z.1) _
      (firstStrip_affine_interval_mem (hrow z.1.1 z.1.1.property _ (htI z.1)) (hclI z.2))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF (0 : ℝ) 1
  have hinner : Continuous (fun z : S × ℝ => ∫ W in γ (t z)..z.1.1.2, f (t z, W)) := by
    have hc := (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).sub
      (hγ.comp ht)).mul hi
    convert hc using 1
    funext z
    change (∫ W in γ (t z)..z.1.1.2, f (t z, W)) =
      (z.1.1.2 - γ (t z)) * (∫ σ in (0 : ℝ)..1, F z σ)
    have he : (∫ σ in (0 : ℝ)..1, F z σ) =
        ∫ σ in (0 : ℝ)..1, f (t z, γ (t z) + (z.1.1.2 - γ (t z)) * σ) := by
      apply intervalIntegral.integral_congr
      intro σ hσ
      have hσ' : 0 ≤ σ ∧ σ ≤ 1 := by simpa using hσ
      simp only [F, cl, min_eq_right hσ'.2, max_eq_right hσ'.1]
    rw [he]
    have H := intervalIntegral.smul_integral_comp_add_mul (fun W => f (t z, W))
      (a := (0 : ℝ)) (b := 1) (z.1.1.2 - γ (t z)) (γ (t z))
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using H.symm
  have hbulk : ContinuousOn (fun p => ∫ t in p.1..χ p.2, ∫ W in γ t..p.2, f (t, W)) S := by
    apply firstStrip_moving_integral continuousOn_fst (hχ.comp continuous_snd).continuousOn
    exact hinner
  exact ⟨hflux, hincoming, hbulk⟩

/-- O2-BOOT (RR-O2 §6.3), vertical sections of the characteristic
integration domain, including the inverse-curve endpoint. -/
private theorem firstStrip_bootstrap_vertical {n : ℕ} (hn : 1 ≤ n)
    {c Lambda eps uIn : ℝ} (hLambda : Lambda < 0) (he : 0 < eps)
    (hce : cEps c eps ≠ 0) (p : ℝ × ℝ) :
    let S := firstStripCommonDomain n c Lambda eps uIn
    let UC := fun V => uCurve (cEps c eps) Lambda (b0vOfV n V)
    p ∈ S → UC p.2 ∈ Icc p.1 (Elem.uEps eps) ∧
      ∀ u ∈ Icc p.1 (UC p.2), (u,p.2) ∈ S := by
  intro S UC hp
  have hmem := firstStripCommonDomain_iff hn (uIn := uIn) hLambda he hce p
  obtain ⟨hu,hlo,hhi⟩ := hmem.1 hp
  have hp0 := hhi.trans_lt (b0Vchart_neg
    (vCurveEps_neg c Lambda eps _ hLambda hce (Elem.uEps_neg he)))
  have hV := b0Vchart_b0vOfV hn hp0
  have hrlo : vCurveEps c Lambda eps p.1 ≤ b0vOfV n p.2 := by
    apply (b0Vchart_le_iff hn
      (vCurveEps_neg c Lambda eps _ hLambda hce (hu.2.trans_lt (Elem.uEps_neg he)))
      (b0vOfV_neg (n := n) hp0)).1
    rwa [hV]
  have hrhi : b0vOfV n p.2 ≤ vCurveEps c Lambda eps (Elem.uEps eps) := by
    apply (b0Vchart_le_iff hn (b0vOfV_neg (n := n) hp0)
      (vCurveEps_neg c Lambda eps _ hLambda hce (Elem.uEps_neg he))).1
    rwa [hV]
  obtain ⟨hU,_,_,_,hseg⟩ := firstStrip_vertical_segment (n := n)
    hLambda he hce hu hrlo hrhi
  refine ⟨hU,?_⟩
  intro u h'u
  have hu0 : u < 0 := h'u.2.trans_lt (hU.2.trans_lt (Elem.uEps_neg he))
  have ht : |u| ∈ Icc |UC p.2| |p.1| := by
    rw [abs_of_neg hu0,abs_of_neg (hU.2.trans_lt (Elem.uEps_neg he)),
      abs_of_neg (hu.2.trans_lt (Elem.uEps_neg he))]
    exact ⟨neg_le_neg h'u.2,neg_le_neg h'u.1⟩
  simpa only [abs_of_neg hu0,neg_neg,hV] using (hseg |u| ht).1

/-- O2-BOOT (RR-O2 §6.3), continuity of the exact three characteristic
integration operators from (B1) and (B2) on the closed common-chart
first strip. All integrations stay in the domain of the given integrand. -/
theorem firstStrip_bootstrap_integrals_continuous {n : ℕ} (hn : 4 ≤ n)
    {c Lambda eps uIn : ℝ} (hLambda : Lambda < 0) (he : 0 < eps)
    (hce : cEps c eps ≠ 0) {f : ℝ × ℝ → ℝ} :
    let S := firstStripCommonDomain n c Lambda eps uIn
    let VC := fun u => b0Vchart n (vCurveEps c Lambda eps u)
    let UC := fun V => uCurve (cEps c eps) Lambda (b0vOfV n V)
    ContinuousOn f S →
    ContinuousOn (fun p => ∫ V in VC p.1..p.2, f (p.1,V)) S ∧
    ContinuousOn (fun p => ∫ u in p.1..UC p.2, f (u,p.2)) S ∧
    ContinuousOn (fun p => ∫ u in p.1..UC p.2, ∫ V in VC u..p.2, f (u,V)) S := by
  intro S VC UC hf
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcv : Continuous (vCurveEps c Lambda eps) := by
    rw [funext (epsilon_curve_monomial hce)]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (by positivity)))).neg
  have hVC : Continuous VC :=
    ((continuous_abs.rpow_const (fun _ => Or.inr (by positivity :
      0 ≤ 1 / (2 * (n : ℝ))))).neg).comp hcv
  have hUC : Continuous UC := by
    have hu : Continuous (uCurve (cEps c eps) Lambda) := by
      unfold uCurve
      exact (continuous_const.mul (continuous_abs.rpow_const
        (fun _ => Or.inr (by unfold alphaC; positivity)))).neg
    exact hu.comp ((continuous_abs.rpow_const
      (fun _ => Or.inr (by positivity : 0 ≤ 2 * (n : ℝ)))).neg)
  have hmem (p : ℝ × ℝ) := firstStripCommonDomain_iff hn1 (uIn := uIn) hLambda he hce p
  have hvertical (p : ℝ × ℝ) (hp : p ∈ S) :=
    firstStrip_bootstrap_vertical hn1 hLambda he hce p hp
  have hrow (p : ℝ × ℝ) (hp : p ∈ S) (u : ℝ) (hu : u ∈ Icc p.1 (UC p.2)) :
      VC u ≤ p.2 := ((hmem (u,p.2)).1 ((hvertical p hp).2 u hu)).2.1
  apply firstStrip_curvilinear_integrals_continuous hVC hUC
    (fun p hp => (hvertical p hp).1.1) hrow ?_ hf
  intro p hp u hu V hV
  obtain ⟨huI,_,hv⟩ := (hmem (u,p.2)).1 ((hvertical p hp).2 u hu)
  exact (hmem (u,V)).2 ⟨huI,hV.1,hV.2.trans hv⟩

end CriticalCollapse.MiscBGB
