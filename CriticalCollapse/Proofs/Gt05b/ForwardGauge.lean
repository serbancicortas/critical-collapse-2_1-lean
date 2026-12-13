module

public import Mathlib
public import CriticalCollapse.Proofs.Model2.GT33Assembly
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section

/-!
# GT-34: the centre-normalised gauge maps to the model gauge

Source: L.935–939. The forward map is
the `c(s)=s` specialization of the GT-33 model-gauge construction.
The reverse primitive and transported normalization are proved in the
`GaugeBack`, `GaugeInterval`, and `GaugeEquivalence` modules.
-/

namespace CriticalCollapse
namespace Gt05b

open Set DoubleNull Model2

/-- GT-34, forward direction: with
centre curve `c(s)=s`, the model-gauge construction uses
`h(s)=2 r̄(uIn,s)` in both null coordinates and transports the solution. -/
theorem gt34_toModelGauge
    {k : ℕ} {Λ uIn v1 : ℝ} {Db : Set (ℝ × ℝ)} {K : Set ℝ}
    {Ω2b rb φb : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ Db Ω2b rb φb)
    (hK : K.OrdConnected) (hKn : K.Nontrivial) (huIn : uIn ∈ K)
    (hK0 : ∀ s ∈ K, uIn ≤ s) (hav : uIn < v1)
    (hcone : ∀ s ∈ Icc uIn v1, (uIn, s) ∈ Db)
    (hconepos : ∀ s ∈ Icc uIn v1, 0 < partialV Db rb (uIn, s))
    (_hNorm : ∀ s ∈ K, partialV Db rb (s, s) = 1 / 2)
    (hΓ : ∀ s ∈ K, (s, s) ∈ Db)
    (hDbS : Db ⊆ {q | q.1 ∈ K ∧ q.1 ≤ q.2 ∧ q.2 ≤ v1})
    (hpastS : IsPastSetIn Db {q | q.1 ∈ K ∧ q.1 ≤ q.2 ∧ q.2 ≤ v1})
    (hRC : HasRegularCentreOn Λ Db {q | q.1 ∈ K ∧ q.2 = q.1} Ω2b rb) :
    let h : ℝ → ℝ := fun s => 2 * rb (uIn, s)
    let hi : ℝ → ℝ := Function.invFunOn h (Icc uIn v1)
    let f : ℝ → ℝ := fun s => h s
    let fi : ℝ → ℝ := Function.invFunOn f K
    let D : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (f q.1, h q.2)) '' Db
    let r : ℝ × ℝ → ℝ := fun p => rb (fi p.1, hi p.2)
    let φ : ℝ × ℝ → ℝ := fun p => φb (fi p.1, hi p.2)
    let Ω2 : ℝ × ℝ → ℝ := fun p => Ω2b (fi p.1, hi p.2) /
      (derivWithin f K (fi p.1) * derivWithin h (Icc uIn v1) (hi p.2))
    IsIncrDiffeoOn (k + 1) f fi K (f '' K) ∧
    IsIncrDiffeoOn (k + 1) h hi (Icc uIn v1) (h '' Icc uIn v1) ∧
    IsDoubleNullSolution k Λ D Ω2 r φ ∧
    f uIn = 0 ∧
    (∀ v ∈ h '' Icc uIn v1, r (0, v) = v / 2) ∧
    HasRegularCentreOn Λ D ((fun q : ℝ × ℝ => (f q.1, h q.2)) ''
      {q : ℝ × ℝ | q.1 ∈ K ∧ q.2 = q.1}) Ω2 r ∧
    D ∩ centerLine = D ∩ (fun q : ℝ × ℝ => (f q.1, h q.2)) ''
      {q : ℝ × ℝ | q.1 ∈ K ∧ q.2 = q.1} ∧
    (∀ s ∈ K, 0 < partialV Db rb (s, s) ∧ partialU Db rb (s, s) < 0) ∧
    D ⊆ domainOfDependence (rb (uIn, v1)) ∧
    IsPastSetIn D (domainOfDependence (rb (uIn, v1))) ∧
    initialCone (rb (uIn, v1)) ⊆ D ∧
    (∀ s, h s = 2 * rb (uIn, s)) ∧ (∀ s, f s = h s) := by
  have hc : ContinuousOn (fun s : ℝ => s) K := continuous_id.continuousOn
  have hmono : MonotoneOn (fun s : ℝ => s) K := fun _ _ _ _ hs => hs
  have hRC' : HasRegularCentreOn Λ Db
      {q | q.1 ∈ K ∧ q.2 = (fun s : ℝ => s) q.1} Ω2b rb := by
    simpa using hRC
  have hGT33 := Model2.gt33_modelGauge (k := k) (Λ := Λ) (Db := Db) (Ω2b := Ω2b) (rb := rb)
      (φb := φb) (K := K) (c := fun s : ℝ => s) (uIn := uIn) (v1 := v1)
      hsol hK hKn huIn hK0 hav hcone hconepos hc hmono hΓ hDbS hpastS hRC'
  simpa only [id_eq] using hGT33

/-- GT-34: at a regular centre, the lapse
transformation with derivative `g'=2a` has centre value one. This is the
centre consistency calculation `Ω²/(2a)² = 4a²/(2a)²`. -/
theorem gt34_centreLapseConsistency
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : BPIds2.RegularCentre Λ D Ω2 r φ) {t : ℝ} (ht : (t, t) ∈ D) :
    Ω2 (t, t) / (2 * partialV D r (t, t)) ^ 2 = 1 := by
  obtain ⟨⟨a, ha, -, hV, hΩ, -, -⟩, -⟩ := BPIds2.gt04_regularCentre_first h ht
  rw [hV, hΩ]
  field_simp [ne_of_gt ha]
  ring

end Gt05b
end CriticalCollapse
