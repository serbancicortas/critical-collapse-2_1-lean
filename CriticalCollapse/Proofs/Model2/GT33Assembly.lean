module

public import Mathlib
public import CriticalCollapse.Proofs.DoubleNull.GT33Centre
public import CriticalCollapse.Proofs.Model2.GT33Cone
public import CriticalCollapse.Proofs.Model2.GT33Steps
public import CriticalCollapse.Model.DomainOfDependence
public import CriticalCollapse.Model.InitialCone

@[expose] public section

/-!
# GT-33, core assembly: model gauge from a general double-null gauge

 GT-33 (L.906-933). This assembles the cone map
(`gt33_coneGaugeMap`), the centre signs (`gt33_centreSigns`), the centre-curve bootstrap
(GT-33#c, `DoubleNull.gt33_centreCurve_contDiff_of_isDoubleNullSolution`) and GT-32
(`DoubleNull.gt32_nullReparamCovariance`). `gt33_modelGauge_core` and `gt33_modelGauge_image` are the two halves;
`gt33_modelGauge` is the node.
-/

namespace CriticalCollapse
namespace Model2

open Set DoubleNull

/-- **GT-33, core (partial)**. Barred gauge: a `C^k` solution
`(Ω̄², r̄, φ̄)` on `D̄ ⊆ K × [a, v̄₁]` (`K` a nondegenerate `ū`-interval containing `ū_in`,
`a = c(ū_in) < v̄₁`), data cone `{ū_in} × [a, v̄₁] ⊆ D̄` with `∂_v̄ r̄ > 0` on the closed cone,
centre `Γ̄ = {v̄ = c(ū)}` the graph of a continuous increasing `c` over `K`, inside `D̄`, `D̄` a past
set of `{v̄ ≥ c(ū)}`, and `RC` on `D̄` relative to `Γ̄`. With `h(s) = 2 r̄(ū_in, s)`, `v = h(v̄)`,
`u = h(c(ū))` and the transported fields, the result is a `C^k` solution on `D = (u,v)(D̄)`,
both gauge maps are increasing `C^{k+1}` diffeomorphisms, the cone is `{u = 0}` with
`r(0, v) = v/2`, `RC` holds on `D` relative to the image of `Γ̄`, the centre is
`D ∩ {u = v}`, and `∂_v̄ r̄ > 0`, `∂_ū r̄ < 0` on `Γ̄`. -/
theorem gt33_modelGauge_core {k : ℕ} {Λ : ℝ} {Db : Set (ℝ × ℝ)} {Ω2b rb φb : ℝ × ℝ → ℝ}
    {K : Set ℝ} {c : ℝ → ℝ} {uIn v1 : ℝ}
    (hsol : IsDoubleNullSolution k Λ Db Ω2b rb φb)
    (hK : K.OrdConnected) (hKn : K.Nontrivial) (huIn : uIn ∈ K) (hav : c uIn < v1)
    (hDb : Db ⊆ K ×ˢ Icc (c uIn) v1)
    (hcone : ∀ s ∈ Icc (c uIn) v1, (uIn, s) ∈ Db)
    (hconepos : ∀ s ∈ Icc (c uIn) v1, 0 < partialV Db rb (uIn, s))
    (hc : ContinuousOn c K) (hmono : MonotoneOn c K) (hΓ : ∀ s ∈ K, (s, c s) ∈ Db)
    (hpast : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2})
    (hRC : HasRegularCentreOn Λ Db {q | q.1 ∈ K ∧ q.2 = c q.1} Ω2b rb) :
    let h : ℝ → ℝ := fun s => 2 * rb (uIn, s)
    let hi : ℝ → ℝ := Function.invFunOn h (Icc (c uIn) v1)
    let f : ℝ → ℝ := fun s => h (c s)
    let fi : ℝ → ℝ := Function.invFunOn f K
    let D : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (f q.1, h q.2)) '' Db
    let r : ℝ × ℝ → ℝ := fun p => rb (fi p.1, hi p.2)
    let φ : ℝ × ℝ → ℝ := fun p => φb (fi p.1, hi p.2)
    let Ω2 : ℝ × ℝ → ℝ := fun p => Ω2b (fi p.1, hi p.2) /
      (derivWithin f K (fi p.1) * derivWithin h (Icc (c uIn) v1) (hi p.2))
    IsIncrDiffeoOn (k + 1) f fi K (f '' K) ∧
    IsIncrDiffeoOn (k + 1) h hi (Icc (c uIn) v1) (h '' Icc (c uIn) v1) ∧
    IsDoubleNullSolution k Λ D Ω2 r φ ∧
    f uIn = 0 ∧
    (∀ v ∈ h '' Icc (c uIn) v1, r (0, v) = v / 2) ∧
    HasRegularCentreOn Λ D ((fun q : ℝ × ℝ => (f q.1, h q.2)) '' {q : ℝ × ℝ | q.1 ∈ K ∧ q.2 = c q.1}) Ω2 r ∧
    D ∩ centerLine = D ∩ (fun q : ℝ × ℝ => (f q.1, h q.2)) '' {q : ℝ × ℝ | q.1 ∈ K ∧ q.2 = c q.1} ∧
    (∀ s ∈ K, 0 < partialV Db rb (s, c s) ∧ partialU Db rb (s, c s) < 0) := by
  intro h hi f fi D r φ Ω2
  have hU : UniqueDiffOn ℝ Db := hsol.2.1
  have hrc : ContDiffOn ℝ (k + 1 : ℕ) rb Db := hsol.2.2.2.1
  have hΩpos : ∀ p ∈ Db, 0 < Ω2b p := hsol.2.2.2.2.2.1
  -- cone map
  obtain ⟨hh, -, -, hcone2⟩ :=
    gt33_coneGaugeMap (k := k) hav hcone hrc hconepos
  -- centre: r = 0, m = 0 on the graph
  have hΓmem : ∀ s ∈ K, (s, c s) ∈ Db ∩ {q | q.1 ∈ K ∧ q.2 = c q.1} :=
    fun s hs => ⟨hΓ s hs, hs, rfl⟩
  have hRC' := hRC
  obtain ⟨hRC1, -, hRC3⟩ := hRC'
  have hr0 : ∀ s ∈ K, rb (s, c s) = 0 := fun s hs => hRC1 _ (hΓmem s hs)
  have hm0 : ∀ s ∈ K, hawkingMass Λ Db Ω2b rb (s, c s) = 0 := fun s hs => hRC3 _ (hΓmem s hs)
  have hsigns := gt33_centreSigns (k := k) hU hrc hK hc hΓ (fun s hs => hΩpos _ (hΓ s hs)) hr0 hm0
    huIn (hconepos _ (left_mem_Icc.2 hav.le))
  -- centre curve `c ∈ C^{k+1}`, `c' > 0`
  obtain ⟨hcd, -, hcC⟩ := gt33_centreCurve_contDiff (k := k) hU hrc hK hKn hc hmono hΓ hpast hr0
    (fun s hs => (hsigns s hs).1) (fun s hs => (hsigns s hs).2)
  have hKU : UniqueDiffOn ℝ K := IsIncrDiffeoOn.uniqueDiffOn_of_nontrivial hK hKn
  have hcpos : ∀ s ∈ K, 0 < derivWithin c K s := fun s hs => by
    rw [(hcd s hs).1.derivWithin (hKU s hs)]; exact (hcd s hs).2
  have hcJ : MapsTo c K (Icc (c uIn) v1) := fun s hs => (hDb (hΓ s hs)).2
  have hf : IsIncrDiffeoOn (k + 1) f fi K (f '' K) :=
    gt33_centreGaugeMap hK hKn hcC hcpos hcJ hh
  -- GT-32
  have e1 : ∀ q ∈ Db, fi (f q.1) = q.1 := fun q hq => hf.leftInvOn (hDb hq).1
  have e2 : ∀ q ∈ Db, hi (h q.2) = q.2 := fun q hq => hh.leftInvOn (hDb hq).2
  have hrr : ∀ q ∈ Db, r (f q.1, h q.2) = rb q := fun q hq => by
    show rb (fi (f q.1), hi (h q.2)) = rb q
    rw [e1 q hq, e2 q hq]
  have hφφ : ∀ q ∈ Db, φ (f q.1, h q.2) = φb q := fun q hq => by
    show φb (fi (f q.1), hi (h q.2)) = φb q
    rw [e1 q hq, e2 q hq]
  have hΩΩ : ∀ q ∈ Db, Ω2 (f q.1, h q.2) = Ω2b q /
      (derivWithin f K q.1 * derivWithin h (Icc (c uIn) v1) q.2) := fun q hq => by
    show Ω2b (fi (f q.1), hi (h q.2)) / (derivWithin f K (fi (f q.1)) *
      derivWithin h (Icc (c uIn) v1) (hi (h q.2))) = _
    rw [e1 q hq, e2 q hq]
  have G := gt32_nullReparamCovariance (Λ := Λ) hf hh hDb rfl hrr hφφ hΩΩ
  have hΓsub : {q : ℝ × ℝ | q.1 ∈ K ∧ q.2 = c q.1} ⊆ K ×ˢ Icc (c uIn) v1 :=
    fun q hq => ⟨hq.1, by rw [hq.2]; exact hcJ hq.1⟩
  have hfu : f uIn = 0 := by
    show 2 * rb (uIn, c uIn) = 0
    rw [hr0 uIn huIn]; ring
  have hfi0 : fi 0 = uIn := by
    rw [← hfu]; exact hf.leftInvOn huIn
  refine ⟨hf, hh, G.1.2 hsol, hfu, ?_, (G.2.2.2.2.1 hsol _ hΓsub).2 hRC, ?_, hsigns⟩
  · intro v hv
    show rb (fi 0, hi v) = v / 2
    rw [hfi0]; exact hcone2 v hv
  · ext p
    constructor
    · rintro ⟨hpD, hpc⟩
      refine ⟨hpD, ?_⟩
      obtain ⟨q, hq, rfl⟩ := hpD
      have hpc' : h (c q.1) = h q.2 := hpc
      have hcq : c q.1 = q.2 := hh.strictMonoOn.injOn (hcJ (hDb hq).1) (hDb hq).2 hpc'
      exact ⟨q, ⟨(hDb hq).1, hcq.symm⟩, rfl⟩
    · rintro ⟨hpD, q, hq, rfl⟩
      refine ⟨hpD, ?_⟩
      show h (c q.1) = h q.2
      rw [hq.2]

/-- **GT-33, image clause** (G33-3): if moreover `D̄` lies in, and
is a past set of, the barred domain of dependence
`S̄ = {(ū, v̄) : ū ∈ K, c(ū) ≤ v̄ ≤ v̄₁}` of `{ū_in} × [c(ū_in), v̄₁]`, then the model-gauge image
`D = (u, v)(D̄)` lies in `T_R = domainOfDependence R`, `R = r̄(ū_in, v̄₁)`, is a past set of `T_R`,
and contains the model cone `initialCone R`. -/
theorem gt33_modelGauge_image {k : ℕ} {Λ : ℝ} {Db : Set (ℝ × ℝ)} {Ω2b rb φb : ℝ × ℝ → ℝ}
    {K : Set ℝ} {c : ℝ → ℝ} {uIn v1 : ℝ}
    (hsol : IsDoubleNullSolution k Λ Db Ω2b rb φb)
    (hK : K.OrdConnected) (hKn : K.Nontrivial) (huIn : uIn ∈ K) (hav : c uIn < v1)
    (hDb : Db ⊆ K ×ˢ Icc (c uIn) v1)
    (hcone : ∀ s ∈ Icc (c uIn) v1, (uIn, s) ∈ Db)
    (hconepos : ∀ s ∈ Icc (c uIn) v1, 0 < partialV Db rb (uIn, s))
    (hc : ContinuousOn c K) (hmono : MonotoneOn c K) (hΓ : ∀ s ∈ K, (s, c s) ∈ Db)
    (hDbS : Db ⊆ {q | q.1 ∈ K ∧ c q.1 ≤ q.2 ∧ q.2 ≤ v1})
    (hpastS : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2 ∧ q.2 ≤ v1})
    (hRC : HasRegularCentreOn Λ Db {q | q.1 ∈ K ∧ q.2 = c q.1} Ω2b rb) :
    let h : ℝ → ℝ := fun s => 2 * rb (uIn, s)
    let f : ℝ → ℝ := fun s => h (c s)
    let D : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (f q.1, h q.2)) '' Db
    D ⊆ domainOfDependence (rb (uIn, v1)) ∧
    IsPastSetIn D (domainOfDependence (rb (uIn, v1))) ∧
    initialCone (rb (uIn, v1)) ⊆ D := by
  intro h f D
  have hpast : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2} := by
    intro p hp q hq h1 h2
    exact hpastS p hp q ⟨hq.1, hq.2, h2.trans (hDbS hp).2.2⟩ h1 h2
  obtain ⟨hf, hh, -, hfu, -⟩ :=
    gt33_modelGauge_core hsol hK hKn huIn hav hDb hcone hconepos hc hmono hΓ hpast hRC
  have hJa : c uIn ∈ Icc (c uIn) v1 := left_mem_Icc.2 hav.le
  have hJb : v1 ∈ Icc (c uIn) v1 := right_mem_Icc.2 hav.le
  have hha : h (c uIn) = 0 := hfu
  have hcJ : ∀ s ∈ K, c s ∈ Icc (c uIn) v1 := fun s hs => (hDb (hΓ s hs)).2
  have hmonoh := hh.strictMonoOn
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2, hq3⟩ := hDbS hq
    have hqJ := (hDb hq).2
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ h (c q.1)
      rw [← hha]; exact hmonoh.monotoneOn hJa (hcJ _ hq1) (hcJ _ hq1).1
    · show h (c q.1) ≤ h q.2
      exact hmonoh.monotoneOn (hcJ _ hq1) hqJ hq2
    · show h q.2 ≤ 2 * rb (uIn, v1)
      exact hmonoh.monotoneOn hqJ hJb hq3
  · rintro _ ⟨pb, hpb, rfl⟩ q ⟨hq0, hq12, hq2R⟩ hq1 hq2
    have hpK := (hDb hpb).1
    have hpJ := (hDb hpb).2
    -- `q.1 ∈ f '' K`, `q.2 ∈ h '' J`
    have hq1I : q.1 ∈ f '' K := by
      have h0 : (0 : ℝ) ∈ f '' K := ⟨uIn, huIn, hfu⟩
      exact hf.ordConnected'.out h0 ⟨pb.1, hpK, rfl⟩ ⟨hq0, hq1⟩
    have hq2J : q.2 ∈ h '' Icc (c uIn) v1 := by
      have h0 : (0 : ℝ) ∈ h '' Icc (c uIn) v1 := ⟨c uIn, hJa, hha⟩
      exact hh.ordConnected'.out h0 ⟨pb.2, hpJ, rfl⟩ ⟨hq0.trans hq12, hq2⟩
    set ub := Function.invFunOn f K q.1
    set vb := Function.invFunOn h (Icc (c uIn) v1) q.2
    have hub : ub ∈ K := hf.mapsTo_inv hq1I
    have hvb : vb ∈ Icc (c uIn) v1 := hh.mapsTo_inv hq2J
    have hfub : f ub = q.1 := hf.rightInvOn hq1I
    have hhvb : h vb = q.2 := hh.rightInvOn hq2J
    have hle1 : ub ≤ pb.1 := (hf.strictMonoOn.le_iff_le hub hpK).1
      (by show f ub ≤ f pb.1; rw [hfub]; exact hq1)
    have hle2 : vb ≤ pb.2 := (hmonoh.le_iff_le hvb hpJ).1
      (by show h vb ≤ h pb.2; rw [hhvb]; exact hq2)
    have hcv : c ub ≤ vb := by
      rw [← hmonoh.le_iff_le (hcJ _ hub) hvb]
      show f ub ≤ h vb
      rw [hfub, hhvb]; exact hq12
    have hmem : (ub, vb) ∈ Db := hpastS pb hpb (ub, vb) ⟨hub, hcv, hvb.2⟩ hle1 hle2
    refine ⟨(ub, vb), hmem, ?_⟩
    show (f ub, h vb) = q
    rw [hfub, hhvb]
  · rintro q ⟨hq1, hq0, hqR⟩
    have hq2J : q.2 ∈ h '' Icc (c uIn) v1 := by
      have h0 : (0 : ℝ) ∈ h '' Icc (c uIn) v1 := ⟨c uIn, hJa, hha⟩
      have hR : 2 * rb (uIn, v1) ∈ h '' Icc (c uIn) v1 := ⟨v1, hJb, rfl⟩
      exact hh.ordConnected'.out h0 hR ⟨hq0, hqR⟩
    obtain ⟨vb, hvb, hhvb⟩ := hq2J
    refine ⟨(uIn, vb), hcone vb hvb, ?_⟩
    have hfu' : f uIn = 0 := hfu
    have hhvb' : h vb = q.2 := hhvb
    show (f uIn, h vb) = q
    rw [hfu', hhvb', ← hq1]

/-- **Graph node GT-33**: model gauge from
any double-null gauge with a regular centre and an untrapped data cone. Barred gauge `(ū, v̄)`: a
`C^k` solution (`k ≥ 2`) `(Ω̄², r̄, φ̄)` on `D̄`; `ū` ranges over the nondegenerate interval `K`
starting at `ū_in`; the data cone `{ū_in} × [c(ū_in), v̄₁] ⊆ D̄` (`c(ū_in) < v̄₁`) has
`∂_v̄ r̄ > 0` on the closed cone, vertex included; the centre `Γ̄ = {v̄ = c(ū)}` is the graph of a
continuous increasing `c` and lies in `D̄`; `RC` holds on `D̄` relative to `Γ̄`; and (G33-3) `D̄`
lies in, and is a past set of, the barred domain of dependence `{ū ∈ K, c(ū) ≤ v̄ ≤ v̄₁}`.
With `h(s) = 2 r̄(ū_in, s)`, `v = h(v̄)`, `u = h(c(ū))` and the GT-32-transported fields:
both gauge maps are increasing `C^{k+1}` diffeomorphisms; the transported fields are a `C^k`
solution on `D`; the cone is `{u = 0}` with `r(0, v) = v/2`; `RC` holds on `D` relative to the
image of `Γ̄`, and that centre is exactly `D ∩ {u = v}`; `∂_v̄ r̄ > 0`, `∂_ū r̄ < 0` on `Γ̄`; `D`
lies in `T_R` (`R = r̄(ū_in, v̄₁)`), is a past set of it and contains the model cone; and the
gauge is intrinsic: `v` is twice the radius where the incoming ray crosses the data cone, `u` is
the `v`-label of the centre point of the outgoing ray. -/
theorem gt33_modelGauge {k : ℕ} {Λ : ℝ} {Db : Set (ℝ × ℝ)} {Ω2b rb φb : ℝ × ℝ → ℝ}
    {K : Set ℝ} {c : ℝ → ℝ} {uIn v1 : ℝ}
    (hsol : IsDoubleNullSolution k Λ Db Ω2b rb φb)
    (hK : K.OrdConnected) (hKn : K.Nontrivial) (huIn : uIn ∈ K) (hK0 : ∀ s ∈ K, uIn ≤ s)
    (hav : c uIn < v1)
    (hcone : ∀ s ∈ Icc (c uIn) v1, (uIn, s) ∈ Db)
    (hconepos : ∀ s ∈ Icc (c uIn) v1, 0 < partialV Db rb (uIn, s))
    (hc : ContinuousOn c K) (hmono : MonotoneOn c K) (hΓ : ∀ s ∈ K, (s, c s) ∈ Db)
    (hDbS : Db ⊆ {q | q.1 ∈ K ∧ c q.1 ≤ q.2 ∧ q.2 ≤ v1})
    (hpastS : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2 ∧ q.2 ≤ v1})
    (hRC : HasRegularCentreOn Λ Db {q | q.1 ∈ K ∧ q.2 = c q.1} Ω2b rb) :
    let h : ℝ → ℝ := fun s => 2 * rb (uIn, s)
    let hi : ℝ → ℝ := Function.invFunOn h (Icc (c uIn) v1)
    let f : ℝ → ℝ := fun s => h (c s)
    let fi : ℝ → ℝ := Function.invFunOn f K
    let D : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (f q.1, h q.2)) '' Db
    let r : ℝ × ℝ → ℝ := fun p => rb (fi p.1, hi p.2)
    let φ : ℝ × ℝ → ℝ := fun p => φb (fi p.1, hi p.2)
    let Ω2 : ℝ × ℝ → ℝ := fun p => Ω2b (fi p.1, hi p.2) /
      (derivWithin f K (fi p.1) * derivWithin h (Icc (c uIn) v1) (hi p.2))
    IsIncrDiffeoOn (k + 1) f fi K (f '' K) ∧
    IsIncrDiffeoOn (k + 1) h hi (Icc (c uIn) v1) (h '' Icc (c uIn) v1) ∧
    IsDoubleNullSolution k Λ D Ω2 r φ ∧
    f uIn = 0 ∧
    (∀ v ∈ h '' Icc (c uIn) v1, r (0, v) = v / 2) ∧
    HasRegularCentreOn Λ D ((fun q : ℝ × ℝ => (f q.1, h q.2)) ''
      {q : ℝ × ℝ | q.1 ∈ K ∧ q.2 = c q.1}) Ω2 r ∧
    D ∩ centerLine = D ∩ (fun q : ℝ × ℝ => (f q.1, h q.2)) ''
      {q : ℝ × ℝ | q.1 ∈ K ∧ q.2 = c q.1} ∧
    (∀ s ∈ K, 0 < partialV Db rb (s, c s) ∧ partialU Db rb (s, c s) < 0) ∧
    D ⊆ domainOfDependence (rb (uIn, v1)) ∧
    IsPastSetIn D (domainOfDependence (rb (uIn, v1))) ∧
    initialCone (rb (uIn, v1)) ⊆ D ∧
    (∀ s, h s = 2 * rb (uIn, s)) ∧ (∀ s, f s = h (c s)) := by
  intro h hi f fi D r φ Ω2
  have hDb : Db ⊆ K ×ˢ Icc (c uIn) v1 := fun q hq =>
    ⟨(hDbS hq).1, (hmono huIn (hDbS hq).1 (hK0 _ (hDbS hq).1)).trans (hDbS hq).2.1,
      (hDbS hq).2.2⟩
  have hpast : IsPastSetIn Db {q | q.1 ∈ K ∧ c q.1 ≤ q.2} := by
    intro p hp q hq h1 h2
    exact hpastS p hp q ⟨hq.1, hq.2, h2.trans (hDbS hp).2.2⟩ h1 h2
  obtain ⟨C1, C2, C3, C4, C5, C6, C7, C8⟩ :=
    gt33_modelGauge_core hsol hK hKn huIn hav hDb hcone hconepos hc hmono hΓ hpast hRC
  obtain ⟨I1, I2, I3⟩ :=
    gt33_modelGauge_image hsol hK hKn huIn hav hDb hcone hconepos hc hmono hΓ hDbS hpastS hRC
  exact ⟨C1, C2, C3, C4, C5, C6, C7, C8, I1, I2, I3, fun _ => rfl, fun _ => rfl⟩

end Model2
end CriticalCollapse
