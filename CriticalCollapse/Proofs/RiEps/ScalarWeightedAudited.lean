module

public import CriticalCollapse.Proofs.RiEps.ScalarSourceAudited

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.3, U3): the primitive
coefficient estimates on a centre segment yield both the second-u scalar
weight and the radius-weighted mixed third derivative. Constants are
fixed before the fields and segment. This is a component, not the full
U1-U11 export. -/
theorem scalarWave_secondU_weighted_audited (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → D ⊆ closure (interior D) →
      ContDiffOn ℝ 2 r D → ContDiffOn ℝ 3 phi D →
      (∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
        partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0) →
      ∀ {u v U X : ℝ}, u ≤ v → 0 < U → 1 ≤ X →
      (∀ t ∈ Icc u v, (u,t) ∈ D) → r (u,u) = 0 →
      (∀ t ∈ Icc u v,
        1/4 ≤ partialV D r (u,t) ∧ partialV D r (u,t) ≤ 3/4 ∧
        |partialU D r (u,t)| ≤ B ∧
        ∃ R : ℝ,
          |partialU D (partialU D r) (u,t)| ≤ B*R ∧
          |partialU D (partialV D r) (u,t)| ≤ B*R ∧
          R*U ≤ B ∧
          |partialU D phi (u,t)| ≤ B/U ∧
          |partialV D phi (u,t)| ≤ B/U*X^(1/2 : ℝ) ∧
          |partialU D (partialV D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ)) →
      |partialU D (partialU D phi) (u,v)| ≤ C/U^2*X^(1/2 : ℝ) ∧
      r (u,v)*|partialU D (partialU D (partialV D phi)) (u,v)| ≤
        C/U^2*X^(1/2 : ℝ) := by
  let K := 3*B^2+2*B^3
  let C := 1+4*K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro D r phi hD hclosure hr hphi heq u v U X huv hU hX hsegment hr0 hrows
  let H := fun t => -3*partialU D r (u,t)*partialU D (partialV D phi) (u,t)-
    partialU D (partialU D r) (u,t)*partialV D phi (u,t)-
    partialU D (partialV D r) (u,t)*partialU D phi (u,t)
  have hsource (t : ℝ) (ht : t ∈ Icc u v) : |H t| ≤ K/U^2*X^(1/2 : ℝ) := by
    obtain ⟨_,_,hq,R,hruu,hruv,hscale,hpu,hpv,hpuv⟩ := hrows t ht
    exact scalarWave_secondU_source_bound_audited hB hU hX hq hruu hruv hpu hpv hpuv hscale
  have hY := scalarWave_secondU_transport hD hclosure hr hphi heq huv hsegment hr0
    (fun t ht => (hrows t ht).1) hsource
  have hC4 : 4*K ≤ C := by dsimp [C]; linarith only []
  have hYbound : |partialU D (partialU D phi) (u,v)| ≤ C/U^2*X^(1/2 : ℝ) := by
    calc
      _ ≤ 4*(K/U^2*X^(1/2 : ℝ)) := hY
      _ = (4*K)/U^2*X^(1/2 : ℝ) := by ring
      _ ≤ _ := by gcongr
  have hp := hsegment v ⟨huv,le_rfl⟩
  have hid := scalarWave_commutedU hD hclosure hr hphi heq hp
  have hphiU : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hphi hD
  have hswap : EqOn (partialU D (partialV D phi)) (partialV D (partialU D phi)) D :=
    fun q hq => partialU_partialV_comm (hphi.of_le (by norm_num)) hD hq (hclosure hq)
  have hthird : partialU D (partialU D (partialV D phi)) (u,v) =
      partialV D (partialU D (partialU D phi)) (u,v) := by
    rw [partialU_congr hswap hp]
    exact partialU_partialV_comm hphiU hD hp (hclosure hp)
  have hnorm : |2*r (u,v)*partialV D (partialU D (partialU D phi)) (u,v)| ≤
      |H v|+|partialV D r (u,v)| *|partialU D (partialU D phi) (u,v)| := by
    have hh : 2*r (u,v)*partialV D (partialU D (partialU D phi)) (u,v) =
        H v-partialV D r (u,v)*partialU D (partialU D phi) (u,v) := by
      dsimp only [H]
      linarith only [hid]
    rw [hh]
    exact (abs_sub _ _).trans (by rw [abs_mul])
  have hrv : |partialV D r (u,v)| ≤ 3/4 := by
    rw [abs_of_nonneg (by linarith only [(hrows v ⟨huv,le_rfl⟩).1])]
    exact (hrows v ⟨huv,le_rfl⟩).2.1
  have hm : |H v|+|partialV D r (u,v)| *|partialU D (partialU D phi) (u,v)| ≤
      4*K/U^2*X^(1/2 : ℝ) := by
    calc
      _ ≤ K/U^2*X^(1/2 : ℝ)+(3/4)*(4*(K/U^2*X^(1/2 : ℝ))) :=
        add_le_add (hsource v ⟨huv,le_rfl⟩) (mul_le_mul hrv hY (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  refine ⟨hYbound,?_⟩
  rw [hthird]
  have hh := hnorm.trans hm
  have hrabs : r (u,v) ≤ |r (u,v)| := le_abs_self _
  have hmul := mul_le_mul_of_nonneg_right hrabs
    (abs_nonneg (partialV D (partialU D (partialU D phi)) (u,v)))
  simp only [abs_mul,show |(2:ℝ)| = 2 by norm_num] at hh
  have htarget : 0 ≤ C/U^2*X^(1/2 : ℝ) := by positivity
  have h4 : 4*K/U^2*X^(1/2 : ℝ) ≤ C/U^2*X^(1/2 : ℝ) := by gcongr
  nlinarith only [hh,hmul,h4,htarget]

end CriticalCollapse.RiEps
