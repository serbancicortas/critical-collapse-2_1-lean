module

public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Model2.GT33Cone
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Model.IsDevelopment

@[expose] public section

namespace CriticalCollapse
namespace MgRestrict2

open Set DoubleNull CentreExt

/-- Graph node MG-RESTRICT: the restricted triangle lies in the
original model triangle. -/
theorem triangle_subset {rIn a b : ℝ} (hab : (a, b) ∈ domainOfDependence rIn) :
    centreTriangle a b ⊆ domainOfDependence rIn := by
  intro p hp
  exact ⟨hab.1.trans hp.1, hp.2.1, hp.2.2.trans hab.2.2⟩

/-- Graph node MG-RESTRICT: the original past-set property
contains the entire outgoing segment through `(a,b)`. -/
theorem cone_subset {k : ℕ} {Λ rIn a b : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) (hp : (a, b) ∈ D) :
    ∀ s ∈ Icc a b, (a, s) ∈ D := by
  intro s hs
  have ht := hd.2.1 hp
  exact hd.2.2.2.1 (a, b) hp (a, s)
    ⟨ht.1, hs.1, hs.2.trans ht.2.2⟩ le_rfl hs.2

/-- Graph node MG-RESTRICT: restriction to a nondegenerate
centre triangle has unique within-domain derivatives. -/
theorem uniqueDiffOn_restriction {k : ℕ} {Λ rIn a b : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) (hp : (a, b) ∈ D) (hab : a < b) :
    UniqueDiffOn ℝ (D ∩ centreTriangle a b) := by
  obtain ⟨U, hU, hDU⟩ := hd.2.2.1
  have hsub := triangle_subset (hd.2.1 hp)
  have he : D ∩ centreTriangle a b = centreTriangle a b ∩ U := by
    rw [hDU]
    ext p
    constructor
    · exact fun h => ⟨h.2, h.1.1⟩
    · exact fun h => ⟨⟨h.2, hsub h.1⟩, h.1⟩
  rw [he]
  exact (uniqueDiffOn_centreTriangle hab).inter hU

/-- Graph node MG-RESTRICT, copied from 's proved
restriction step: the equations and regular centre restrict before transport. -/
theorem solutionAndRegularCentre
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D Q : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hsub : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) :
    IsDoubleNullSolution k Λ Q Ω2 r φ ∧
      HasRegularCentreOn Λ Q centerLine Ω2 r := by
  rcases hdev with ⟨_, _, _, _, _, hsol, hreg, hmass, _⟩
  have hsolQ := Model2.isDoubleNullSolution_mono hsol hsub hQ
  have hrC1 : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1
    exact_mod_cast (show 1 ≤ k + 1 by omega))
  refine ⟨hsolQ, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact ((hreg p (hsub hp.1)).2).mpr hp.2
  · intro p hp
    have hpD : p ∈ D := hsub hp.1
    have hrp := hreg p hpD
    have hne : r p ≠ 0 := by
      intro hz
      exact hp.2 (hrp.2.1 hz)
    exact lt_of_le_of_ne hrp.1 (Ne.symm hne)
  · intro p hp
    have hpD := hsub hp.1
    have hdiff := hrC1.differentiableOn (by norm_num) p hpD
    have hu := Model2.partialU_subset hsub hQ hp.1 hdiff
    have hv := Model2.partialV_subset hsub hQ hp.1 hdiff
    unfold hawkingMass
    rw [hu, hv]
    exact hmass p hpD hp.2

/-- Graph node MG-RESTRICT: a common increasing null
gauge sends the closed centre triangle bijectively onto the model triangle. -/
theorem gauge_triangle {m : ℕ} {a b R : ℝ} {h hi : ℝ → ℝ}
    (hg : IsIncrDiffeoOn m h hi (Icc a b) (Icc 0 (2 * R))) :
    let F := fun q : ℝ × ℝ => (h q.1, h q.2)
    let G := fun p : ℝ × ℝ => (hi p.1, hi p.2)
    MapsTo F (centreTriangle a b) (domainOfDependence R) ∧
    MapsTo G (domainOfDependence R) (centreTriangle a b) ∧
    LeftInvOn G F (centreTriangle a b) ∧
    RightInvOn G F (domainOfDependence R) := by
  intro F G
  have hbox : ∀ q ∈ centreTriangle a b, q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b :=
    fun q hq => ⟨⟨hq.1, hq.2.1.trans hq.2.2⟩, ⟨hq.1.trans hq.2.1, hq.2.2⟩⟩
  have htbox : ∀ p ∈ domainOfDependence R,
      p.1 ∈ Icc 0 (2 * R) ∧ p.2 ∈ Icc 0 (2 * R) :=
    fun p hp => ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hu, hv⟩ := hbox q hq
    exact ⟨(hg.mapsTo hu).1, hg.strictMonoOn.monotoneOn hu hv hq.2.1,
      (hg.mapsTo hv).2⟩
  · intro p hp
    obtain ⟨hu, hv⟩ := htbox p hp
    exact ⟨(hg.mapsTo_inv hu).1, hg.symm.strictMonoOn.monotoneOn hu hv hp.2.1,
      (hg.mapsTo_inv hv).2⟩
  · intro q hq
    obtain ⟨hu, hv⟩ := hbox q hq
    exact Prod.ext (hg.leftInvOn hu) (hg.leftInvOn hv)
  · intro p hp
    obtain ⟨hu, hv⟩ := htbox p hp
    exact Prod.ext (hg.rightInvOn hu) (hg.rightInvOn hv)

/-- Graph node MG-RESTRICT: relative openness in the
closed triangle is preserved by the common null gauge. -/
theorem gauge_relativelyOpen {m : ℕ} {a b R : ℝ} {h hi : ℝ → ℝ}
    (hg : IsIncrDiffeoOn m h hi (Icc a b) (Icc 0 (2 * R)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      (fun q : ℝ × ℝ => (h q.1, h q.2)) '' (U ∩ centreTriangle a b) =
        V ∩ domainOfDependence R := by
  let F := fun q : ℝ × ℝ => (h q.1, h q.2)
  let G := fun p : ℝ × ℝ => (hi p.1, hi p.2)
  obtain ⟨hF, hG, hGF, hFG⟩ := gauge_triangle hg
  change LeftInvOn G F (centreTriangle a b) at hGF
  have hGc : ContinuousOn G (domainOfDependence R) := by
    have hu : MapsTo Prod.fst (domainOfDependence R) (Icc 0 (2 * R)) :=
      fun p hp => ⟨hp.1, hp.2.1.trans hp.2.2⟩
    have hv : MapsTo Prod.snd (domainOfDependence R) (Icc 0 (2 * R)) :=
      fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2⟩
    exact (hg.contDiffOn_inv.continuousOn.comp continuousOn_fst hu).prodMk
      (hg.contDiffOn_inv.continuousOn.comp continuousOn_snd hv)
  obtain ⟨V, hV, he⟩ := continuousOn_iff'.mp hGc U hU
  refine ⟨V, hV, ?_⟩
  change F '' (U ∩ centreTriangle a b) = V ∩ domainOfDependence R
  rw [← he]
  ext p
  constructor
  · rintro ⟨q, ⟨hqU, hqT⟩, rfl⟩
    exact ⟨by change G (F q) ∈ U; rw [hGF hqT]; exact hqU, hF hqT⟩
  · rintro ⟨hpU, hpT⟩
    exact ⟨G p, ⟨hpU, hG hpT⟩, hFG hpT⟩

/--: induced scalar cone datum, using the inverse of the
original radius on the closed segment `[a,b]`. This carrier is unfrozen. -/
noncomputable def inducedData (a b : ℝ) (r φ : ℝ × ℝ → ℝ) (ρ : ℝ) : ℝ :=
  φ (a, Function.invFunOn (fun s => r (a, s)) (Icc a b) ρ)

/-- Graph node MG-RESTRICT: the inverse-radius
datum is exactly the scalar trace after the GT-33 cone map. -/
theorem inducedData_eq {m : ℕ} {a b R : ℝ} {r φ : ℝ × ℝ → ℝ} {hi : ℝ → ℝ}
    (hg : IsIncrDiffeoOn m (fun s => 2 * r (a, s)) hi (Icc a b) (Icc 0 (2 * R)))
    {v : ℝ} (hv : v ∈ Icc 0 (2 * R)) :
    inducedData a b r φ (v / 2) = φ (a, hi v) := by
  have hinj : InjOn (fun s => r (a, s)) (Icc a b) := by
    intro x hx y hy hxy
    exact hg.strictMonoOn.injOn hx hy (congrArg (fun t : ℝ => 2 * t) hxy)
  have hrv : r (a, hi v) = v / 2 := by
    have he := hg.rightInvOn hv
    linarith
  have he := hinj.leftInvOn_invFunOn (hg.mapsTo_inv hv)
  rw [hrv] at he
  unfold inducedData
  rw [he]

end MgRestrict2

open Set DoubleNull CentreExt MgRestrict2

/-- Graph node MG-RESTRICT (with the node's explicit
positive-cone-derivative premise): restrict a development through `(a,b)` to
`D ∩ Δ(a,b)`, then use the intrinsic model gauge `h(s)=2r(a,s)` on both null
coordinates. The transported fields develop the induced inverse-radius datum
on the model triangle of outer radius `r(a,b)`, in the same classical class.
All derivatives and regularity are taken within their displayed domains. -/
theorem mgRestrict_inducedDevelopment
    {k : ℕ} {Λ rIn a b : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hp : (a, b) ∈ D) (hab : a < b)
    (hpos : ∀ s ∈ Icc a b, 0 < partialV D r (a, s)) :
    let h : ℝ → ℝ := fun s => 2 * r (a, s)
    let hi : ℝ → ℝ := Function.invFunOn h (Icc a b)
    let Q := D ∩ centreTriangle a b
    let E := (fun q : ℝ × ℝ => (h q.1, h q.2)) '' Q
    let rn : ℝ × ℝ → ℝ := fun p => r (hi p.1, hi p.2)
    let φn : ℝ × ℝ → ℝ := fun p => φ (hi p.1, hi p.2)
    let Ωn : ℝ × ℝ → ℝ := fun p => Ω2 (hi p.1, hi p.2) /
      (derivWithin h (Icc a b) (hi p.1) * derivWithin h (Icc a b) (hi p.2))
    IsDevelopment k Λ (r (a, b)) (inducedData a b r φ) E Ωn rn φn := by
  intro h hi Q E rn φn Ωn
  let R := r (a, b)
  let F := fun q : ℝ × ℝ => (h q.1, h q.2)
  let G := fun p : ℝ × ℝ => (hi p.1, hi p.2)
  have hcone := cone_subset hd hp
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_restriction hd hp hab
  have hQD : Q ⊆ D := inter_subset_left
  obtain ⟨hsolQ, hRCQ⟩ := solutionAndRegularCentre hd hQD hQ
  obtain ⟨hg, -, -, -⟩ := Model2.gt33_coneGaugeMap (k := k) hab hcone
    hd.2.2.2.2.2.1.2.2.2.1 hpos
  change IsIncrDiffeoOn (k + 1) h hi (Icc a b) (h '' Icc a b) at hg
  have haI : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hbI : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hreg := hd.2.2.2.2.2.2.1
  have ha : h a = 0 := by
    change 2 * r (a, a) = 0
    rw [(hreg (a, a) (hcone a haI)).2.mpr rfl]
    ring
  have hb : h b = 2 * R := rfl
  have himg : h '' Icc a b = Icc 0 (2 * R) := by
    have he := hg.contDiffOn.continuousOn.image_Icc_of_monotoneOn hab.le
      hg.strictMonoOn.monotoneOn
    rwa [ha, hb] at he
  have hg' : IsIncrDiffeoOn (k + 1) h hi (Icc a b) (Icc 0 (2 * R)) := by
    rw [← himg]
    exact hg
  have hi0 : hi 0 = a := by
    rw [← ha]
    exact hg'.leftInvOn haI
  have hR : 0 < R := by
    have hrp := hreg (a, b) hp
    exact lt_of_le_of_ne hrp.1 (Ne.symm (fun hz => hab.ne (hrp.2.mp hz)))
  have hbox : centreTriangle a b ⊆ Icc a b ×ˢ Icc a b := by
    intro q hq
    exact ⟨⟨hq.1, hq.2.1.trans hq.2.2⟩, ⟨hq.1.trans hq.2.1, hq.2.2⟩⟩
  have hDb : Q ⊆ Icc a b ×ˢ Icc a b := fun q hq => hbox hq.2
  have hrr : ∀ q ∈ Q, rn (h q.1, h q.2) = r q := by
    intro q hq
    change r (hi (h q.1), hi (h q.2)) = r q
    rw [hg'.leftInvOn (hDb hq).1, hg'.leftInvOn (hDb hq).2]
  have hφφ : ∀ q ∈ Q, φn (h q.1, h q.2) = φ q := by
    intro q hq
    change φ (hi (h q.1), hi (h q.2)) = φ q
    rw [hg'.leftInvOn (hDb hq).1, hg'.leftInvOn (hDb hq).2]
  have hΩΩ : ∀ q ∈ Q, Ωn (h q.1, h q.2) = Ω2 q /
      (derivWithin h (Icc a b) q.1 * derivWithin h (Icc a b) q.2) := by
    intro q hq
    change Ω2 (hi (h q.1), hi (h q.2)) /
      (derivWithin h (Icc a b) (hi (h q.1)) *
        derivWithin h (Icc a b) (hi (h q.2))) = _
    rw [hg'.leftInvOn (hDb hq).1, hg'.leftInvOn (hDb hq).2]
  have C := gt32_nullReparamCovariance (Λ := Λ) hg' hg' hDb
    (D := E) rfl hrr hφφ hΩΩ
  obtain ⟨hF, hG, hGF, hFG⟩ := gauge_triangle hg'
  change MapsTo F (centreTriangle a b) (domainOfDependence R) at hF
  change MapsTo G (domainOfDependence R) (centreTriangle a b) at hG
  change RightInvOn G F (domainOfDependence R) at hFG
  have hFT : F '' centreTriangle a b = domainOfDependence R := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hF hq
    · intro hpT
      exact ⟨G p, hG hpT, hFG hpT⟩
  have hET : E ⊆ domainOfDependence R := by
    rintro p ⟨q, hq, rfl⟩
    exact hF hq.2
  have hTsub := triangle_subset (hd.2.1 hp)
  obtain ⟨U, hU, hDU⟩ := hd.2.2.1
  have hQU : Q = U ∩ centreTriangle a b := by
    change D ∩ centreTriangle a b = _
    rw [hDU]
    ext q
    constructor
    · exact fun hq => ⟨hq.1.1, hq.2⟩
    · exact fun hq => ⟨⟨hq.1, hTsub hq.2⟩, hq.2⟩
  have hEopen : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ E = V ∩ domainOfDependence R := by
    obtain ⟨V, hV, he⟩ := gauge_relativelyOpen hg' hU
    refine ⟨V, hV, ?_⟩
    change F '' Q = V ∩ domainOfDependence R
    rw [hQU]
    exact he
  have hpastQ : IsPastSetIn Q (centreTriangle a b) := by
    intro p hpQ q hqT hu hv
    exact ⟨hd.2.2.2.1 p hpQ.1 q (hTsub hqT) hu hv, hqT⟩
  have hpastE : IsPastSetIn E (domainOfDependence R) := by
    have he := (C.2.2.2.1 (centreTriangle a b) hbox).2 hpastQ
    change IsPastSetIn E (F '' centreTriangle a b) at he
    rwa [hFT] at he
  have hconeE : initialCone R ⊆ E := by
    intro p hpC
    have hpT : p ∈ domainOfDependence R :=
      ⟨by rw [hpC.1], by rw [hpC.1]; exact hpC.2.1, hpC.2.2⟩
    have hGpD : G p ∈ D := by
      change (hi p.1, hi p.2) ∈ D
      rw [hpC.1, hi0]
      exact hcone _ (hg'.mapsTo_inv hpC.2)
    exact ⟨G p, ⟨hGpD, hG hpT⟩, hFG hpT⟩
  refine ⟨hR, hET, hEopen, hpastE, hconeE, C.1.2 hsolQ, ?_, ?_, ?_⟩
  · rintro p ⟨q, hq, rfl⟩
    rw [hrr q hq]
    have hrq := hreg q hq.1
    refine ⟨hrq.1, ?_⟩
    rw [hrq.2]
    change q.1 = q.2 ↔ h q.1 = h q.2
    exact ⟨congrArg h, hg'.strictMonoOn.injOn (hDb hq).1 (hDb hq).2⟩
  · rintro p ⟨q, hq, rfl⟩ hc
    rw [(C.2.2.1 hsolQ q hq).1]
    exact hRCQ.2.2 q ⟨hq, hg'.strictMonoOn.injOn (hDb hq).1 (hDb hq).2 hc⟩
  · intro p hpC
    change r (hi p.1, hi p.2) = p.2 / 2 ∧
      φ (hi p.1, hi p.2) = inducedData a b r φ (p.2 / 2)
    rw [hpC.1, hi0]
    refine ⟨?_, (inducedData_eq hg' hpC.2).symm⟩
    have he := hg'.rightInvOn hpC.2
    change 2 * r (a, hi p.2) = p.2 at he
    linarith

end CriticalCollapse
