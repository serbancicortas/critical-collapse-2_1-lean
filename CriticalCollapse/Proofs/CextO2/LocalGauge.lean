module

public import CriticalCollapse.Proofs.CextO2.BaseBounds
public import CriticalCollapse.Proofs.C3Gauge.Local
public import CriticalCollapse.Proofs.C3Gauge.Restrictions

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt BdBondi Gt05b DoubleNull

/-- Graph node CTX-PERS#step0, source adapter:
the frozen development's centre clauses give the landed regular-centre carrier. -/
theorem regularCentre_of_development {k : ℕ} {Λ R : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R d D Ω r φ) : HasRegularCentreOn Λ D centerLine Ω r := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact (hdev.2.2.2.2.2.2.1 p hp.1).2.mpr hp.2
  · intro p hp
    have hh := hdev.2.2.2.2.2.2.1 p hp.1
    exact lt_of_le_of_ne hh.1 (Ne.symm (fun hz => hp.2 (hh.2.mp hz)))
  · intro p hp
    exact hdev.2.2.2.2.2.2.2.1 p hp.1 hp.2

/-- Graph node CTX-PERS#step0 / GT-CT-CEXT-O: the source two-sided lapse bounds imply K >= 1. -/
theorem ctxPersStep0_one_le_K {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (ha : 0 ≤ a)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ) : 1 ≤ K := by
  have h0D : (0,0) ∈ D := hdev.2.2.2.2.1 ⟨rfl,le_rfl,by linarith [hdev.1]⟩
  have h0 : (0,0) ∈ lowerRegion a D := ⟨le_rfl,le_rfl,ha,h0D⟩
  have hK : 0 < K := (hdev.2.2.2.2.2.1.2.2.2.2.2.1 _ h0D).trans_le (hb.lapseUpper _ h0)
  have hh := mul_le_mul_of_nonneg_right ((hb.lapseLower _ h0).trans (hb.lapseUpper _ h0)) hK.le
  rw [inv_mul_cancel₀ hK.ne'] at hh
  nlinarith

/-- Graph node CTX-PERS#step0, local gauge bounds
: every local centre-normalizing map has derivative
in [2/K,2K] and uniformly bounded second derivative. Constants are independent
of the chosen centre subtriangle. Derivatives remain within its closed interval. -/
theorem ctxPersStep0_localGauge_jets {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let f := C3Gauge.loc4GaugeMap Q r c
    ContDiffOn ℝ 3 f (Icc c b) ∧ f c = c ∧
    (∀ t ∈ Icc c b,
      derivWithin f (Icc c b) t = 2*partialV D r (t,t) ∧
      2/K ≤ derivWithin f (Icc c b) t ∧ derivWithin f (Icc c b) t ≤ 2*K) ∧
    (∀ t ∈ Icc c b,
      derivWithin (derivWithin f (Icc c b)) (Icc c b) t =
        2*partialV D (partialV D r) (t,t) ∧
      |derivWithin (derivWithin f (Icc c b)) (Icc c b) t| ≤
        2*|geometryBound K a (|Λ|)|) := by
  dsimp only
  let Q := centreTriangle c b
  let f := C3Gauge.loc4GaugeMap Q r c
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hF,hfc,hfd,_⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  have hΓ (t : ℝ) (ht : t ∈ Icc c b) : (t,t) ∈ lowerRegion a D := hsub ⟨ht.1,le_rfl,ht.2⟩
  have he : ∀ t ∈ Icc c b, derivWithin f (Icc c b) t = 2*partialV D r (t,t) := by
    intro t ht
    rw [hfd t ht, Model2.partialV_subset hQD hQ ⟨ht.1,le_rfl,ht.2⟩
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hΓ t ht).2.2.2)]
  refine ⟨hF.contDiffOn,hfc,?_,?_⟩
  · intro t ht
    refine ⟨he t ht,?_,?_⟩
    · rw [he t ht,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hb.radiusVLower _ (hΓ t ht)) (by norm_num)
    · rw [he t ht]
      exact mul_le_mul_of_nonneg_left (hb.radiusVUpper _ (hΓ t ht)) (by norm_num)
  · intro t ht
    have hA := BPIds2.gt04_centre_aDerivative (BPIds2.gt04_regularCentre_of_isDevelopment hdev)
      (hΓ t ht).2.2.2
    have hA' := hA.mono (fun s hs => (hΓ s hs).2.2.2)
    have hdd : derivWithin (derivWithin f (Icc c b)) (Icc c b) t =
        2*partialV D (partialV D r) (t,t) :=
      (((hA'.const_mul 2).congr (fun s hs => he s hs) (he t ht))).derivWithin (uniqueDiffOn_Icc hcb t ht)
    refine ⟨hdd,?_⟩
    rw [hdd,abs_mul,show |(2:ℝ)|=2 by norm_num]
    apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hh := ctxPersP1_geometry hdev hb (hΓ t ht)
    have hG := le_abs_self (geometryBound K a |Λ|)
    linarith [abs_nonneg (partialV D (fun p => Real.log (Ω p)) (t,t)),
      abs_nonneg (partialU D (fun p => Real.log (Ω p)) (t,t)),
      abs_nonneg (partialU D (partialU D r) (t,t)),
      abs_nonneg (partialU D (partialV D r) (t,t)),
      abs_nonneg (partialV D (partialU D r) (t,t))]

/-- Graph node CTX-PERS#step0, normalized radius lower bound
: in every local centre-normalized gauge,
2r >= K^(-2)(f(v)-f(u)). This is Rbar >= K^(-2) off the centre.
The estimate uses only the source K and the landed gauge slope formula. -/
theorem ctxPersStep0_localGauge_radius {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let f := C3Gauge.loc4GaugeMap (centreTriangle c b) r c
    ∀ p ∈ centreTriangle c b, f p.2-f p.1 ≤ 2*K^2*r p := by
  dsimp only
  let f := C3Gauge.loc4GaugeMap (centreTriangle c b) r c
  have hj := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  intro p hp
  have hpL := hsub hp
  have hK : 0 < K := (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p hpL.2.2.2).trans_le (hb.lapseUpper _ hpL)
  have hd : ∀ t ∈ Icc c b, HasDerivWithinAt f (derivWithin f (Icc c b) t) (Icc c b) t :=
    fun t ht => (hj.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hm := (convex_Icc c b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by positivity : 0 ≤ 2/K) (hj.2.2.1 t ht).2.1)]
      exact (hj.2.2.1 t ht).2.2)
    (show p.1 ∈ Icc c b from ⟨hp.1,hp.2.1.trans hp.2.2⟩)
    (show p.2 ∈ Icc c b from ⟨hp.1.trans hp.2.1,hp.2.2⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.2.1)] at hm
  have hr := (div_le_iff₀ hK).mp (ctxPersStep0_radius_lower hdev hb hpL)
  calc f p.2-f p.1 ≤ |f p.2-f p.1| := le_abs_self _
    _ ≤ 2*K*(p.2-p.1) := hm
    _ ≤ 2*K*(r p*K) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 2*K^2*r p := by ring

end CriticalCollapse.CextO2
