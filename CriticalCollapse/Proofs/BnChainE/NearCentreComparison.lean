module

public import CriticalCollapse.Proofs.BnChainE.NearCentreLower
public import CriticalCollapse.Proofs.Bnc238.Lipschitz
public import CriticalCollapse.Proofs.Bnc181.CentreRect

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Loc4 Loc4b GtCt14 CentreExt

/-- Graph node BND-NC, the GT-CT-14 comparison step
. The complete landed solution-map
theorem is applied, and its uniqueness identifies both actual
class solutions with the map. No solution-map or Lipschitz
conclusion is assumed as an additional input. -/
theorem bndNc_class_lipschitz {Λ M t₀ δ : ℝ} (hΛ : Λ < 0)
    (hδ : 0 < δ) (hδM : δ ≤ delta14 M) {F G : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hMF : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M)
    (hMG : 4*(1+|Λ|+fC2Norm t₀ δ G^2) ≤ M)
    {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    topTripleDistance (deltaJ t₀ δ) X Y ≤
      lipschitz14Constant M*fC2Norm t₀ δ (fun t => F t-G t) := by
  have hM : 4*(1+|Λ|) ≤ M := by nlinarith [sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨_,_,H⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  obtain ⟨S,hS,hLip⟩ := H t₀ δ hδ hδM
  have hx := (hS F hF hMF).2.2.2.1 X hX
  have hy := (hS G hG hMG).2.2.2.1 Y hY
  rw [Bnc238.topTripleDistance_congr hx hy]
  exact hLip F G hF hG hMF hMG

/-- Graph node BND-NC, actual normalized lower triangles
. Derived centre data and the
landed gauge theorem put both frozen solutions in GT-CT-14's
class, including triangles below u_in in the reference extension.
The only centre conditions are the source normalization. -/
theorem bndNc_frozen_triangle {Λ M t₀ δ : ℝ} (hΛ : Λ < 0)
    (hδ : 0 < δ) (hδM : δ ≤ delta14 M)
    {Ω₁ r₁ φ₁ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hs₁ : IsDoubleNullSolution 2 Λ (centreTriangle t₀ (t₀+δ)) Ω₁ r₁ φ₁)
    (hs₀ : IsDoubleNullSolution 2 Λ (centreTriangle t₀ (t₀+δ)) Ω₀ r₀ φ₀)
    (hpos₁ : ∀ p ∈ centreTriangle t₀ (t₀+δ), p.1 < p.2 → 0 < r₁ p)
    (hpos₀ : ∀ p ∈ centreTriangle t₀ (t₀+δ), p.1 < p.2 → 0 < r₀ p)
    (hc₁ : ∀ t ∈ Icc t₀ (t₀+δ), r₁ (t,t)=0 ∧
      partialV (centreTriangle t₀ (t₀+δ)) r₁ (t,t)=1/2 ∧ Ω₁ (t,t)=1)
    (hc₀ : ∀ t ∈ Icc t₀ (t₀+δ), r₀ (t,t)=0 ∧
      partialV (centreTriangle t₀ (t₀+δ)) r₀ (t,t)=1/2 ∧ Ω₀ (t,t)=1)
    (hM₁ : 4*(1+|Λ|+fC2Norm t₀ δ (fun t => φ₁ (t,t))^2) ≤ M)
    (hM₀ : 4*(1+|Λ|+fC2Norm t₀ δ (fun t => φ₀ (t,t))^2) ≤ M) :
    topTripleDistance (deltaJ t₀ δ)
      (pullbackRhoT r₁,(fun q => Real.log (pullbackRhoT Ω₁ q)),pullbackRhoT φ₁)
      (pullbackRhoT r₀,(fun q => Real.log (pullbackRhoT Ω₀ q)),pullbackRhoT φ₀) ≤
      lipschitz14Constant M*fC2Norm t₀ δ (fun t => φ₁ (t,t)-φ₀ (t,t)) := by
  have hab : t₀ < t₀+δ := by linarith
  have hr₁ := Bnc181.bnc04_hasRegularCentre hab hs₁ hpos₁
    (fun t ht => (hc₁ t ht).1) (fun t ht => (hc₁ t ht).2.1) (fun t ht => (hc₁ t ht).2.2)
  have hr₀ := Bnc181.bnc04_hasRegularCentre hab hs₀ hpos₀
    (fun t ht => (hc₀ t ht).1) (fun t ht => (hc₀ t ht).2.1) (fun t ht => (hc₀ t ht).2.2)
  obtain ⟨hF,hX⟩ := C3Gauge.loc4Gauge_classUJ hΛ hδ hs₁ hr₁
    (fun t ht => (hc₁ t ht).2.1) (fun t ht => (hc₁ t ht).2.2)
  obtain ⟨hG,hY⟩ := C3Gauge.loc4Gauge_classUJ hΛ hδ hs₀ hr₀
    (fun t ht => (hc₀ t ht).2.1) (fun t ht => (hc₀ t ht).2.2)
  exact bndNc_class_lipschitz hΛ hδ hδM hF hG hM₁ hM₀ hX hY

/-- Graph node BND-NC, the common data ball on every sliding
interval. Restriction of the
within-interval C2 norm does not increase it, including endpoints. -/
theorem bndNc_data_norm_restrict {a b t δ : ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hδ : 0 < δ) (hf : ContDiffOn ℝ 2 F (Icc a b))
    (hsub : Icc t (t+δ) ⊆ Icc a b) :
    fC2Norm t δ F ≤ fC2Norm a (b-a) F := by
  apply Bnc238.fC2Norm_le_of_pointwise (fC2Norm_nonneg _ _ _)
  intro j hj x hx
  have hs : MapsTo (fun x : ℝ => x+0) (Icc t (t+δ)) (Icc a b) :=
    fun x hx => by simpa only [add_zero] using hsub hx
  have he := topData_translated_jet (by linarith : t < t+δ)
    (hf.of_le (by exact_mod_cast hj)) hs hx
  simp only [add_zero] at he
  rw [he]
  have hreg : ContDiffOn ℝ 2 F (Icc a (a+(b-a))) := by simpa using hf
  simpa only [add_sub_cancel] using
    abs_iteratedDerivWithin_le_fC2Norm (by linarith : 0 < b-a) hreg hj
      (show x ∈ Icc a (a+(b-a)) by simpa using hsub hx)

/-- Graph node BND-NC, from the actual data jets to the common
C2 data norm. This finite-order
argument uses all orders zero, one and two on the full interval. -/
theorem bndNc_data_norm_tendsto {a b : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hab : a < b) (hF : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (F n) (Icc a b))
    (hG : ContDiffOn ℝ 2 G (Icc a b))
    (hlim : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (F n) (Icc a b))
      (iteratedDerivWithin j G (Icc a b)) atTop (Icc a b)) :
    Tendsto (fun n => fC2Norm a (b-a) (fun t => F n t-G t)) atTop (𝓝 0) := by
  have hu := uniqueDiffOn_Icc hab
  rw [Metric.tendsto_nhds]
  intro η hη
  have hb : ∀ᶠ n in atTop, ∀ j ≤ 2, ∀ x ∈ Icc a b,
      |iteratedDerivWithin j (F n) (Icc a b) x-iteratedDerivWithin j G (Icc a b) x| < η/2 := by
    have hh := (Filter.eventually_all (ι := Fin 3)).mpr (fun j =>
      (Metric.tendstoUniformlyOn_iff.mp (hlim j (by omega))) (η/2) (by positivity))
    filter_upwards [hh] with n hn j hj x hx
    simpa only [Real.dist_eq,abs_sub_comm] using hn ⟨j,by omega⟩ x hx
  filter_upwards [hb,hF] with n hn hFn
  have hnorm : fC2Norm a (b-a) (fun t => F n t-G t) ≤ η/2 := by
    apply Bnc238.fC2Norm_le_of_pointwise (by positivity)
    intro j hj x hx
    have hx' : x ∈ Icc a b := by simpa using hx
    have hder := iteratedDerivWithin_sub (n := j) hx' hu
      ((hFn x hx').of_le (by exact_mod_cast hj)) ((hG x hx').of_le (by exact_mod_cast hj))
    change |iteratedDerivWithin j (F n-G) (Icc a (a+(b-a))) x| ≤ _
    simpa only [add_sub_cancel,hder] using (hn j hj x hx').le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (fC2Norm_nonneg _ _ _)]
  linarith

end CriticalCollapse.BnChainE
