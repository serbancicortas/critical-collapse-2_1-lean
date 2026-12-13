module

public import CriticalCollapse.Proofs.LocexRi184.GarfinkleWithin
public import CriticalCollapse.Proofs.LocexRi184.MixedSub
public import CriticalCollapse.Proofs.Rij276.Geometry

@[expose] public section
namespace CriticalCollapse.Rie278
open Set DoubleNull LocexRi184 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-JET (C2PHI-I L128–145): comparison with the
same-datum Garfinkle triple gives all literal within-domain scalar and
radius difference jets through order two. Only the two wave equations
in the landed regular-centre carrier are used; no null constraint is needed. -/
theorem c2phiJet_regularCentre (C : J0c.RegularCentre) (c : ℝ)
    (hsub : C.D ⊆ garfinkleDomain)
    (hg : ∀ s ∈ Icc C.a C.b, C.scalar (s,s) = -c*Real.log (-s))
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    (∀ i j : ℕ, i+j ≤ 2 →
      (partialU C.D)^[i] ((partialV C.D)^[j]
        (fun q => C.scalar q-garfinklePhi c q)) (s,s) = 0) ∧
    (∀ i j : ℕ, i+j ≤ 2 →
      (partialU C.D)^[i] ((partialV C.D)^[j]
        (fun q => C.radius q-garfinkleR q)) (s,s) = 0) := by
  let G := garfinkleWithin C c hsub
  have htrace : EqOn C.trace G.trace (Icc C.a C.b) :=
    garfinkleWithin_trace C c hsub hg
  have hp := C.diagonal hs
  obtain ⟨r0,ru,rv,ruu,ruv,rvv,p0,pu,pv,puu,puv,pvv⟩ :=
    riaJet_compareSecond C G rfl rfl htrace hs
  constructor
  · intro i j hij
    rw [mixedPartial_sub (f := C.scalar) (g := garfinklePhi c) C.unique i j
      (C.scalarC2.of_le (by exact_mod_cast hij))
      (G.scalarC2.of_le (by exact_mod_cast hij)) hp]
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> first
      | omega
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using p0
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using pu
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using pv
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using puu
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using puv
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using pvv
  · intro i j hij
    rw [mixedPartial_sub (f := C.radius) (g := garfinkleR) C.unique i j
      (C.radiusC2.of_le (by exact_mod_cast hij))
      (G.radiusC2.of_le (by exact_mod_cast hij)) hp]
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> first
      | omega
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using r0
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using ru
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using rv
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using ruu
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using ruv
      | simpa only [G,garfinkleWithin,Function.iterate_zero_apply,
          Function.iterate_succ_apply'] using rvv

/-- Graph node C2PHI-JET (C2PHI-I L128–145): on every centre point
of the source Region I, the scalar difference has zero full two-jet,
the three second radius partials vanish and the first u radius partial
is -1/2. The radius difference also has zero full two-jet. The source
P1 condition supplies outward tubes even at u=u_in. C2 regularity and
the two wave equations suffice, so this export holds for any real Lambda
and does not require the unused quantitative H-r, H-Omega or U bounds. -/
theorem c2phiJet {Λ c K uIn : ℝ} (hK : 0 < K) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1) {Ω r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (regionK (c^2) K uIn))
    (hφ : ContDiffOn ℝ 2 φ (regionK (c^2) K uIn))
    (hscalar : ∀ p ∈ regionK (c^2) K uIn,
      2*r p*partialU (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) φ) p =
        -(partialU (regionK (c^2) K uIn) r p*partialV (regionK (c^2) K uIn) φ p)-
          partialV (regionK (c^2) K uIn) r p*partialU (regionK (c^2) K uIn) φ p)
    (hradius : ∀ p ∈ regionK (c^2) K uIn,
      2*partialU (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r) p =
        Λ*Ω p*r p)
    (hcentre : ∀ t ∈ Ico uIn 0, r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    ∀ t ∈ Ico uIn 0,
      (∀ i j : ℕ, i+j ≤ 2 →
        (partialU D)^[i] ((partialV D)^[j]
          (fun q => φ q-garfinklePhi c q)) (t,t) = 0) ∧
      partialV D (partialV D r) (t,t) = 0 ∧
      partialU D (partialU D r) (t,t) = 0 ∧
      partialU D (partialV D r) (t,t) = 0 ∧
      partialU D r (t,t) = -1/2 ∧
      (∀ i j : ℕ, i+j ≤ 2 →
        (partialU D)^[i] ((partialV D)^[j]
          (fun q => r q-garfinkleR q)) (t,t) = 0) := by
  intro D t ht
  obtain ⟨b,h,htb,hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1 ht
  have hI (s : ℝ) (hs : s ∈ Icc t b) : s ∈ Ico uIn 0 :=
    ⟨ht.1.trans hs.1,hs.2.trans_lt hb⟩
  let C : J0c.RegularCentre := {
    D := D, a := t, b := b, h := h, Λ := Λ,
    radius := r, scalar := φ, lapse := Ω,
    hab := htb, hb := hb, hh := hh,
    unique := riaBc_region_uniqueDiff (sq_nonneg c) hK huIn hP1,
    radiusC2 := hr, scalarC2 := hφ, segment := htube,
    radiusZero := fun s hs => (hcentre s (hI s hs)).1,
    radiusV := fun s hs => (hcentre s (hI s hs)).2.1,
    waveScalar := hscalar, waveRadius := hradius }
  have hsub : C.D ⊆ garfinkleDomain := by
    intro p hp
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have htrace : ∀ s ∈ Icc C.a C.b, C.scalar (s,s) = -c*Real.log (-s) :=
    fun s hs => (hcentre s (hI s hs)).2.2
  have hs : t ∈ Icc C.a C.b := ⟨le_rfl,htb.le⟩
  obtain ⟨hjet,hrjet⟩ := c2phiJet_regularCentre C c hsub htrace hs
  obtain ⟨huv,hvv,huu⟩ := J0c.rr63Dc2J0_radiusSecond C hs
  exact ⟨hjet,hvv,huu,huv,J0c.rr63Dc2J0_radiusU C hs,hrjet⟩

end CriticalCollapse.Rie278
