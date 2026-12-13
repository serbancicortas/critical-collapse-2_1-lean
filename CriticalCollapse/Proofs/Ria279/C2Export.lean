module

public import CriticalCollapse.Proofs.Ria279.C2Source
public import CriticalCollapse.Proofs.Rie278.Jets

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E (C2PHI-I L67–106,L111–275): full source
conclusion with the constant C fixed before the initial time, as required
by. The L1 scalar two-jet and radius second v-jet clauses
(C2PHI-I L128–145; L24–32) follow from the landed
`Rie278.c2phiJet`; the remaining clauses follow from `c2phiE_source`.
The existing `c2phiE` in C2Energy prevents reusing that name here. -/
theorem c2phiE_export {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let f := fun q => φ q-phi c q
    ∀ p ∈ (regionK (c^2) K uIn),
      (1/4 ≤ partialV (regionK (c^2) K uIn) r p ∧ partialV (regionK (c^2) K uIn) r p ≤ 3/4 ∧
        1/4 ≤ -partialU (regionK (c^2) K uIn) r p ∧ -partialU (regionK (c^2) K uIn) r p ≤ 3/4 ∧
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
        2*r p/3 ≤ radius p ∧ radius p ≤ 2*r p) ∧
      (∀ t, (t,t) ∈ regionK (c^2) K uIn →
        f (t,t) = 0 ∧
        partialU (regionK (c^2) K uIn) f (t,t) = 0 ∧
        partialV (regionK (c^2) K uIn) f (t,t) = 0 ∧
        partialU (regionK (c^2) K uIn) (partialU (regionK (c^2) K uIn) f) (t,t) = 0 ∧
        partialU (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) f) (t,t) = 0 ∧
        partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) f) (t,t) = 0) ∧
      (∀ t, (t,t) ∈ regionK (c^2) K uIn →
        partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r) (t,t) = 0) ∧
      |scalarForcing (regionK (c^2) K uIn) r c p| ≤ 4*C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      energy (regionK (c^2) K uIn) f p ≤ 256*C^2*(r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 ∧
      |f p| ≤ T*min ((r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialU (regionK (c^2) K uIn) f p| ≤ T*min ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        (r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialV (regionK (c^2) K uIn) f p| ≤ T*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialU (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) f) p| ≤ T*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
  intro CG A B T f p hpD
  let D := regionK (c^2) K uIn
  have H := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ p hpD
  have hjets := Rie278.c2phiJet hK huIn hP1 (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1
    (fun q hqD => (hs.2.2.2.2.2.2 q hqD).1)
    (fun q hqD => (hs.2.2.2.2.2.2 q hqD).2.1)
    (fun t ht => by
      obtain ⟨b,h,htb,_hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1 ht
      have htD : (t,t) ∈ D := by
        simpa using htube t ⟨le_rfl,htb.le⟩ 0 ⟨le_rfl,hh.le⟩
      exact ⟨(hΓ t htD).1,(hΓ t htD).2.1,(hΓ t htD).2.2.2.2⟩)
  have he : EqOn (fun q => φ q-garfinklePhi c q) f D := by
    intro q hqD
    dsimp only [f]
    rw [GarfProv.phi_eq c (regionK_subset_D0 hK hqD)]
  have eU := GarfProv.eqOn_partialU he
  have eV := GarfProv.eqOn_partialV he
  have eUU := GarfProv.eqOn_partialU eU
  have eUV := GarfProv.eqOn_partialU eV
  have eVV := GarfProv.eqOn_partialV eV
  refine ⟨H.1,?_,?_,H.2⟩
  · intro t htD
    have hj := (hjets t ⟨htD.1,htD.2.1⟩).1
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [← he htD]
      simpa only [Function.iterate_zero_apply] using hj 0 0 (by omega)
    · rw [← eU htD]
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hj 1 0 (by omega)
    · rw [← eV htD]
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hj 0 1 (by omega)
    · rw [← eUU htD]
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hj 2 0 (by omega)
    · rw [← eUV htD]
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hj 1 1 (by omega)
    · rw [← eVV htD]
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hj 0 2 (by omega)
  · intro t htD
    exact (hjets t ⟨htD.1,htD.2.1⟩).2.1

end CriticalCollapse.Ria279
