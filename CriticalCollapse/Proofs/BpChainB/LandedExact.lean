module

public import CriticalCollapse.Proofs.BpChainB.BarExact
public import CriticalCollapse.Proofs.BpChainB.LandedMatching

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom

/-- Graph node BP-PERT-LOC#exact-representations, for every source exponent p >= 2: all R1-R6 and all
outgoing-edge identities on the actual bar-transformed developments.
No unproved predecessor input is required; the landed Prio17 chart
agreement lemmas provide the original-model matching.
Boundary matching, theta shift, radius positivity and interior density
are proved internally from the frozen developments and read-only lemmas. -/
theorem bpPertLoc_exactRepresentations_landed {p : ℕ} (hp : 2 ≤ p) {Λ R vStar lam : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {datum : ℝ → ℝ}
    {D0 D : Set (ℝ × ℝ)} {O0 r0 phi0 O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R datum D0 O0 r0 phi0)
    (hD0 : D0 = {p ∈ domainOfDependence R | p.1 < vStar})
    (hm : IsMaximalDevelopment 3 Λ R (BpChainC.General.phiLam p datum vStar lam) D O r phi)
    {uTop vTop : ℝ} (huTop : uTop ∈ Ico (-vStar) 0)
    (hvTop : vTop ∈ Icc 0 (2*R-vStar))
    (hKD : Icc (-vStar) uTop ×ˢ Icc 0 vTop ⊆ barD r0 vStar (D ∩ {q | q.1 < vStar}))
    (hrvl : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 vTop,
      0 < partialV (barD r0 vStar (D ∩ {q | q.1 < vStar})) (barPull r0 vStar r) q)
    (hrv0 : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 vTop,
      0 < partialV (barD r0 vStar D0) (barPull r0 vStar r0) q) :
    let E := barD r0 vStar D0
    let F := barD r0 vStar (D ∩ {q | q.1 < vStar})
    let Ob := barO r0 vStar O0
    let Ol := barO r0 vStar O
    let rb := barPull r0 vStar r0
    let rl := barPull r0 vStar r
    let pb := barPull r0 vStar phi0
    let pl := barPull r0 vStar phi
    let R := Icc (-vStar) uTop ×ˢ Icc 0 vTop
    let g0 := renormLapse E Ob rb
    let gl := renormLapse F Ol rl
    let theta0 := renormDvPhi E rb pb
    let thetal := renormDvPhi F rl pl
    let bl := coneB (-Λ) (-vStar) F Ol rl
    (∀ q ∈ R,
      thetal q - theta0 q = Real.exp (bl q) *
        (lam * q.2 ^ p + ∫ t in (-vStar)..q.1, perturbationError (-Λ) E F Ob rb pb Ol rl pl (t,q.2) * Real.exp (-bl (t,q.2))) ∧
      partialV F rl q / partialV E rb q = Real.exp (-((-Λ) / 2) * ∫ t in (-vStar)..q.1,
        (rl (t,q.2) * gl (t,q.2) - rb (t,q.2) * g0 (t,q.2))) ∧
      rl q - rb q = (∫ t in (0 : ℝ)..q.2, (partialV F rl (q.1,t) - partialV E rb (q.1,t))) ∧
      Real.log (gl q) - Real.log (g0 q) = (∫ t in (0 : ℝ)..q.2,
        (thetal (q.1,t) ^ 2 * partialV F rl (q.1,t) - theta0 (q.1,t) ^ 2 * partialV E rb (q.1,t))) ∧
      partialU F rl q - partialU E rb q = (∫ t in (0 : ℝ)..q.2,
        (-((-Λ) / 2) * rl (q.1,t) * gl (q.1,t) * partialV F rl (q.1,t) -
          (-((-Λ) / 2) * rb (q.1,t) * g0 (q.1,t) * partialV E rb (q.1,t)))) ∧
      Real.sqrt (rl q) * partialU F pl q - Real.sqrt (rb q) * partialU E pb q =
        -(∫ t in (0 : ℝ)..q.2, (partialU F rl (q.1,t) * partialV F rl (q.1,t) * thetal (q.1,t) / (2 * rl (q.1,t)) -
          partialU E rb (q.1,t) * partialV E rb (q.1,t) * theta0 (q.1,t) / (2 * rb (q.1,t))))) ∧
      ∀ v ∈ Icc 0 vTop, rl ((-vStar),v) - rb ((-vStar),v) = 0 ∧
        partialV F rl ((-vStar),v) - partialV E rb ((-vStar),v) = 0 ∧ thetal ((-vStar),v) - theta0 ((-vStar),v) = lam * v ^ p := by
  dsimp only
  let DC := D ∩ {q : ℝ × ℝ | q.1 < vStar}
  have hdC := Prio17.development_before hvStar.1 hm.1
  have hDuC : ∀ q ∈ DC, q.1 < vStar := fun _ hq => hq.2
  have hu0 : ∀ p ∈ D0, p.1 < vStar := fun p hp => (hD0 ▸ hp).2
  have hcov := Prio17.bpGauge_covariance_development hΛ hvStar hD0 hm0 hdC hDuC
  have hcov0 := Prio17.bpGauge_covariance_development hΛ hvStar hD0 hm0 hm0.1 hu0
  have hl := BpChainA.solution_two_of_three hcov.1
  have hb := BpChainA.solution_two_of_three hcov0.1
  have hdata := landed_bar_cone_matching hp hΛ hvStar hm0 hD0 hm
  obtain ⟨hf,hn⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD0
  have hKE : Icc (-vStar) uTop ×ˢ Icc 0 vTop ⊆ barD r0 vStar D0 := by
    intro q hq
    have hi := hf.mapsTo_inv ⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩
    refine ⟨(incomingInverse r0 vStar q.1,q.2+vStar),⟨?_,?_⟩,?_⟩
    · rw [hD0]
      exact ⟨⟨hi.1,by linarith only [hi.2,hq.2.1],by linarith only [hq.2.2,hvTop.2]⟩,hi.2⟩
    · change vStar ≤ q.2+vStar; linarith only [hq.2.1]
    · exact Prod.ext (hf.rightInvOn ⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩) (by dsimp [barMap]; ring)
  have hnorm0 : ∀ u ∈ Icc (-vStar) uTop, barPull r0 vStar r0 (u,0) = -u/2 := by
    intro u hu
    have hh := hn u ⟨hu.1,hu.2.trans_lt huTop.2⟩
    dsimp only [barPull]; rw [zero_add]; linarith only [hh]
  have hnorml : ∀ u ∈ Icc (-vStar) uTop, barPull r0 vStar r (u,0) = -u/2 := by
    intro u hu
    rw [(hdata.1 u ⟨hu.1,hu.2.trans_lt huTop.2⟩).2.2.2.1,hnorm0 u hu]
  have hrl := rectangle_radius_lower hl huTop.2 hKD hnorml hrvl
  have hr0 := rectangle_radius_lower hb huTop.2 hKE hnorm0 hrv0
  have hrho : 0 < |uTop|/2 := by rw [abs_of_neg huTop.2]; linarith only [huTop.2]
  have hPiD := bar_domain_mem_closure_interior hΛ hvStar hm0.1 hD0 hdC hDuC
  have hPiE := bar_domain_mem_closure_interior hΛ hvStar hm0.1 hD0 hm0.1 hu0
  have hmatch := incoming_cone_matching (L := -Λ) (by simpa only [neg_neg] using hl)
    (by simpa only [neg_neg] using hb)
    (fun u hu => (hdata.1 u hu).1) (fun u hu => (hdata.1 u hu).2.1)
    (fun u hu => ⟨(hdata.1 u hu).2.2.1,(hdata.1 u hu).2.2.2.1,(hdata.1 u hu).2.2.2.2.1⟩)
    (fun u hu => (hdata.1 u hu).2.2.2.2.2)
  have hwidth : 0 < 2*R-vStar := by linarith only [hvStar.2]
  have hdvl := normalized_cone_dv (L := -Λ) (by simpa only [neg_neg] using hl) hwidth
    (fun v hv => (hdata.2 v hv).1) (fun v hv => (hdata.2 v hv).2.2.1)
  have hdvb := normalized_cone_dv (L := -Λ) (by simpa only [neg_neg] using hb) hwidth
    (fun v hv => (hdata.2 v hv).2.1) (fun v hv => (hdata.2 v hv).2.2.2.1)
  exact exact_representations_on_rectangle (p := p) (L := -Λ)
    (by simpa only [neg_neg] using hl) (by simpa only [neg_neg] using hb)
    hKD hKE (fun q hq => hPiD (hKD hq)) (fun q hq => hPiE (hKE hq))
    (fun q hq => hrho.trans_le (hrl q hq)) (fun q hq => hrho.trans_le (hr0 q hq)) hrvl hrv0
    (fun u hu => hmatch u ⟨hu.1,hu.2.trans_lt huTop.2⟩)
    (fun v hv =>
      ⟨((hdata.2 v ⟨hv.1,hv.2.trans hvTop.2⟩).2.2.1).trans
        ((hdata.2 v ⟨hv.1,hv.2.trans hvTop.2⟩).2.2.2.1).symm,
       hdvl v ⟨hv.1,hv.2.trans hvTop.2⟩,hdvb v ⟨hv.1,hv.2.trans hvTop.2⟩,
       (hdata.2 v ⟨hv.1,hv.2.trans hvTop.2⟩).2.2.2.2⟩)

end CriticalCollapse.BpChainB
