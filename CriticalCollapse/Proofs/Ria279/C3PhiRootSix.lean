module

public import CriticalCollapse.Proofs.Ria279.C3PhiUniformWeightedSix
public import CriticalCollapse.Proofs.Ria279.C3PhiUniformScalarSix
public import CriticalCollapse.Proofs.Ria279.C3PhiSourceContinuousSix
public import CriticalCollapse.Proofs.Ria279.C3PhiBulkFive
public import CriticalCollapse.Proofs.Ria279.C3PhiWeightIdentitySix
public import CriticalCollapse.Proofs.Ria279.F2RootFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3PHI (RI-GAPS-B L254–325): the literal weighted
source bound off Gamma, scalar third-derivative bound on all D, and
integrability with the same bulk bound on every subinterval. One Q(|Lambda|,C0)
is fixed before c,K,time and fields. Only source H/U/P1 is assumed. -/
theorem ribC3phi_source6 (Λ C : ℝ) (hΛ : Λ < 0) (hC : 1 ≤ C) :
    ∃ Q > 0, ∀ (c K uIn : ℝ)
    (_hc : 3/4 ≤ c^2) (_hc1 : c^2 < 1) (_hK : 0 < K) (_huIn : uIn < 0)
    (_hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (_hP1 : K*|uIn|^(c^2+1) < 1)
    (_hunit : |uIn| ≤ 1)
    (Ω r φ : ℝ × ℝ → ℝ) (_hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (_hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (_hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (_hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (_hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (_hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (_hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2))
    , let D := regionK (c^2) K uIn
      let f := fun q => φ q-phi c q
      let G := partialV D (partialV D (partialU D (partialV D (fun q => Real.sqrt (r q)*f q))))
      (∀ p ∈ D, p.1 < p.2 → |G p| ≤ Q*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialV D f)) p| ≤ Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, ∀ a b : ℝ, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        IntervalIntegrable (fun s => G (s,p.2)) volume p.1 p.2 ∧
        (∫ s in a..b, |G (s,p.2)|) ≤ 8*Q*Real.sqrt (r p)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) := by
  obtain ⟨QG,hQG,HG⟩ := ribC3phi_PG2_source6 Λ C hΛ hC
  obtain ⟨QS,hQS,HS⟩ := ribC3phi_scalar_source6 Λ C hΛ hC
  let Q := QG+QS
  have hQ : 0 < Q := add_pos hQG hQS
  have hQGl : QG ≤ Q := le_add_of_nonneg_right hQS.le
  have hQSl : QS ≤ Q := le_add_of_nonneg_left hQG.le
  refine ⟨Q,hQ,?_⟩
  intro c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hp hq hrr hφ3 hΩ D f G
  have HGP := HG c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hp hq hrr hφ3 hΩ
  have HSC := HS c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hp hq hrr hφ3 hΩ
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hpos (q : ℝ × ℝ) (hqD : q ∈ D) (hlt : q.1 < q.2) : 0 < r q := by
    linarith only [(E q hqD).1.2.2.2.2.1,hlt]
  have Hbound (p : ℝ × ℝ) (hpD : p ∈ D) (hlt : p.1 < p.2) :
      |G p| ≤ Q*(|p.1|/|p.2|)^(c^2)*|p.1|/(Real.sqrt (r p)*|p.2|^2) := by
    exact (HGP p hpD hlt).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQGl
        (Real.rpow_nonneg (by positivity) _)) (abs_nonneg p.1)) (by positivity))
  refine ⟨?_,?_,?_⟩
  · intro p hpD hlt
    have hw := ribC3phi_sourceWeight6 (d := c^2) (hpos p hpD hlt)
      (abs_pos.mpr hpD.2.1.ne) (abs_pos.mpr (hD0 hpD).2.ne)
    calc
      _ ≤ Q*(|p.1|/|p.2|)^(c^2)*|p.1|/(Real.sqrt (r p)*|p.2|^2) := Hbound p hpD hlt
      _ = Q*((|p.1|/|p.2|)^(c^2)*|p.1|/(Real.sqrt (r p)*|p.2|^2)) := by ring
      _ = _ := by rw [hw]; ring
  · intro p hpD
    exact (HSC p hpD).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hQSl (Real.rpow_nonneg (abs_nonneg p.1) _))
      (Real.rpow_nonneg (abs_nonneg p.2) _))
  · intro p hpD a b hua hab hbv
    have htri : centreTriangle p.1 p.2 ⊆ D := riaEs_region_triangle (sq_nonneg c) hK hpD
    have hseg (s : ℝ) (hs' : s ∈ Ioo p.1 p.2) : (s,p.2) ∈ D ∩ {q : ℝ × ℝ | q.1 < q.2} :=
      ⟨htri ⟨hs'.1.le,hs'.2.le,le_rfl⟩,hs'.2⟩
    have hGc : ContinuousOn (fun s => G (s,p.2)) (Ioo p.1 p.2) :=
      (ribC3phi_waveSecond_continuous_off6 (c := c) hs hD0 hpos).comp (by fun_prop) hseg
    let T := |p.1|^(c^2+1)*|p.2|^(-c^2-2)
    have hT : 0 ≤ T := by dsimp only [T]; positivity
    have hR : 0 ≤ r p := by linarith only [(E p hpD).1.2.2.2.2.1,hpD.2.2.1]
    have hbnd (s : ℝ) (hs' : s ∈ Ioo p.1 p.2) :
        |G (s,p.2)| ≤ Q/Real.sqrt (r (s,p.2))*T := by
      have hqD := (hseg s hs').1
      have hu : 0 < |s| := abs_pos.mpr hqD.2.1.ne
      have hv : 0 < |p.2| := abs_pos.mpr (hD0 hpD).2.ne
      have hsu : |s| ≤ |p.1| := by
        rw [abs_of_neg hqD.2.1,abs_of_neg hpD.2.1]
        linarith only [hs'.1]
      have hwt := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg s) hsu (by nlinarith only [sq_nonneg c] : 0 ≤ c^2+1))
        (Real.rpow_nonneg (abs_nonneg p.2) (-c^2-2))
      have he := ribF2_finalWeight (d := c^2) hu hv
      calc
        _ ≤ Q*(|s|/|p.2|)^(c^2)*|s|/(Real.sqrt (r (s,p.2))*|p.2|^2) := Hbound (s,p.2) hqD hs'.2
        _ = (Q/Real.sqrt (r (s,p.2)))*(|s|^(c^2+1)*|p.2|^(-c^2-2)) := by rw [← he]; ring
        _ ≤ (Q/Real.sqrt (r (s,p.2)))*T := mul_le_mul_of_nonneg_left hwt (by positivity)
    have hh := ribC3phi_bulk_subinterval5 hpD.2.2.1 hua hab hbv hR hQ.le hT hGc
      (fun s hs' => (E (s,p.2) (hseg s hs').1).1.2.2.2.2.1)
      (by linarith only [(E p hpD).1.2.2.2.2.1]) hbnd
    exact ⟨hh.1,by simpa only [T,mul_assoc] using hh.2⟩

end CriticalCollapse.Ria279
