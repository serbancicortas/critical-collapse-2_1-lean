module

public import CriticalCollapse.Proofs.BpChainB.ExactRepresentations
public import CriticalCollapse.Proofs.BpChainB.InitialCone

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Model2

/-- BP-PERT-LOC#exact-representations,:
equality of field values on the incoming cone and the source one-sided v
derivative agreement imply all four incoming matching identities used in
R3-R6. Tangential derivatives are derived within the closed cone segments. -/
theorem incoming_cone_matching {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u0 : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hlineD : ∀ u ∈ Ico u0 0, (u,(0 : ℝ)) ∈ D)
    (hlineE : ∀ u ∈ Ico u0 0, (u,(0 : ℝ)) ∈ E)
    (hfields : ∀ u ∈ Ico u0 0, Ol (u,0) = O0 (u,0) ∧ rl (u,0) = r0 (u,0) ∧ phil (u,0) = phi0 (u,0))
    (hdv : ∀ u ∈ Ico u0 0, partialV D rl (u,0) = partialV E r0 (u,0)) :
    ∀ u ∈ Ico u0 0, rl (u,0) = r0 (u,0) ∧
      renormLapse D Ol rl (u,0) = renormLapse E O0 r0 (u,0) ∧
      partialU D rl (u,0) = partialU E r0 (u,0) ∧
      Real.sqrt (rl (u,0))*partialU D phil (u,0) = Real.sqrt (r0 (u,0))*partialU E phi0 (u,0) := by
  have hpartial : ∀ {f g : ℝ × ℝ → ℝ}, DifferentiableOn ℝ f D → DifferentiableOn ℝ g E →
      (∀ t ∈ Ico u0 0, f (t,0) = g (t,0)) → ∀ u ∈ Ico u0 0, partialU D f (u,0) = partialU E g (u,0) := by
    intro f g hf hg heq u hu
    let m := u/2
    have hum : u < m := by dsimp [m]; linarith only [hu.2]
    have hm0 : m < 0 := by dsimp [m]; linarith only [hu.2]
    have hsub : Icc u0 m ⊆ Ico u0 0 := fun t ht => ⟨ht.1,ht.2.trans_lt hm0⟩
    have hu' : u ∈ Icc u0 m := ⟨hu.1,hum.le⟩
    have hdL := BpTsc.traceU_derivative (hf _ (hlineD u hu)) (fun t ht => hlineD t (hsub ht))
    have hd0 := BpTsc.traceU_derivative (hg _ (hlineE u hu)) (fun t ht => hlineE t (hsub ht))
    have he : HasDerivWithinAt (fun t => f (t,0)) (partialU E g (u,0)) (Icc u0 m) u :=
      hd0.congr_of_mem (fun t ht => heq t (hsub ht)) hu'
    have hud := uniqueDiffOn_Icc (hu.1.trans_lt hum) u hu'
    exact (hdL.derivWithin hud).symm.trans (he.derivWithin hud)
  have hr := hpartial (hl.2.2.2.1.differentiableOn (by norm_num))
    (hb.2.2.2.1.differentiableOn (by norm_num)) (fun t ht => (hfields t ht).2.1)
  have hp := hpartial (hl.2.2.2.2.1.differentiableOn (by norm_num))
    (hb.2.2.2.2.1.differentiableOn (by norm_num)) (fun t ht => (hfields t ht).2.2)
  intro u hu
  refine ⟨(hfields u hu).2.1,?_,hr u hu,?_⟩
  · change Ol (u,0)/partialV D rl (u,0) = O0 (u,0)/partialV E r0 (u,0)
    rw [(hfields u hu).1,hdv u hu]
  · rw [(hfields u hu).2.1,hp u hu]

/-- BP-PERT-LOC#exact-representations,:
R1-R6 and every outgoing-edge identity follow from field-value matching and
the source cone data. All tangential incoming derivatives and normalized
outgoing radius derivatives are derived here. The original solution domains
and their interior-density facts remain explicit source-geometry inputs;
this helper does not replace the full model BP-RED/BP-GAUGE instantiation. -/
theorem exact_representations_of_cone_values {p : ℕ} {L u0 uTop vTop lam : ℝ}
    {D E : Set (ℝ × ℝ)} {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ}
    (huTop : uTop ∈ Ico u0 0) (hvTop : 0 < vTop)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hKD : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ D)
    (hKE : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ E)
    (hPiD : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ closure (interior D))
    (hPiE : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ closure (interior E))
    (hrl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < rl q)
    (hr0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < r0 q)
    (hrvl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < partialV D rl q)
    (hrv0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < partialV E r0 q)
    (hlineD : ∀ u ∈ Ico u0 0, (u,(0 : ℝ)) ∈ D)
    (hlineE : ∀ u ∈ Ico u0 0, (u,(0 : ℝ)) ∈ E)
    (hfields : ∀ u ∈ Ico u0 0, Ol (u,0) = O0 (u,0) ∧ rl (u,0) = r0 (u,0) ∧ phil (u,0) = phi0 (u,0))
    (hdv : ∀ u ∈ Ico u0 0, partialV D rl (u,0) = partialV E r0 (u,0))
    (hnormL : ∀ v ∈ Icc 0 vTop, rl (u0,v) = (v-u0)/2)
    (hnorm0 : ∀ v ∈ Icc 0 vTop, r0 (u0,v) = (v-u0)/2)
    (hshift : ∀ v ∈ Icc 0 vTop, renormDvPhi D rl phil (u0,v)-renormDvPhi E r0 phi0 (u0,v) = lam*v^p) :
    let R := Icc u0 uTop ×ˢ Icc 0 vTop
    let g0 := renormLapse E O0 r0
    let gl := renormLapse D Ol rl
    let theta0 := renormDvPhi E r0 phi0
    let thetal := renormDvPhi D rl phil
    let bl := coneB L u0 D Ol rl
    (∀ q ∈ R,
      thetal q - theta0 q = Real.exp (bl q) *
        (lam * q.2 ^ p + ∫ t in u0..q.1, perturbationError L E D O0 r0 phi0 Ol rl phil (t,q.2) * Real.exp (-bl (t,q.2))) ∧
      partialV D rl q / partialV E r0 q = Real.exp (-(L / 2) * ∫ t in u0..q.1,
        (rl (t,q.2) * gl (t,q.2) - r0 (t,q.2) * g0 (t,q.2))) ∧
      rl q - r0 q = (∫ t in (0 : ℝ)..q.2, (partialV D rl (q.1,t) - partialV E r0 (q.1,t))) ∧
      Real.log (gl q) - Real.log (g0 q) = (∫ t in (0 : ℝ)..q.2,
        (thetal (q.1,t) ^ 2 * partialV D rl (q.1,t) - theta0 (q.1,t) ^ 2 * partialV E r0 (q.1,t))) ∧
      partialU D rl q - partialU E r0 q = (∫ t in (0 : ℝ)..q.2,
        (-(L / 2) * rl (q.1,t) * gl (q.1,t) * partialV D rl (q.1,t) -
          (-(L / 2) * r0 (q.1,t) * g0 (q.1,t) * partialV E r0 (q.1,t)))) ∧
      Real.sqrt (rl q) * partialU D phil q - Real.sqrt (r0 q) * partialU E phi0 q =
        -(∫ t in (0 : ℝ)..q.2, (partialU D rl (q.1,t) * partialV D rl (q.1,t) * thetal (q.1,t) / (2 * rl (q.1,t)) -
          partialU E r0 (q.1,t) * partialV E r0 (q.1,t) * theta0 (q.1,t) / (2 * r0 (q.1,t))))) ∧
      ∀ v ∈ Icc 0 vTop, rl (u0,v) - r0 (u0,v) = 0 ∧
        partialV D rl (u0,v) - partialV E r0 (u0,v) = 0 ∧ thetal (u0,v) - theta0 (u0,v) = lam * v ^ p := by
  have hmatch := incoming_cone_matching hl hb hlineD hlineE hfields hdv
  have hsegD : ∀ t ∈ Icc 0 vTop, (u0,t) ∈ D := fun t ht =>
    hKD ⟨⟨le_rfl,huTop.1⟩,ht⟩
  have hsegE : ∀ t ∈ Icc 0 vTop, (u0,t) ∈ E := fun t ht =>
    hKE ⟨⟨le_rfl,huTop.1⟩,ht⟩
  have hdL := normalized_cone_dv hl hvTop hsegD hnormL
  have hd0 := normalized_cone_dv hb hvTop hsegE hnorm0
  exact exact_representations_on_rectangle hl hb hKD hKE hPiD hPiE hrl hr0 hrvl hrv0
    (fun u hu => hmatch u ⟨hu.1,hu.2.trans_lt huTop.2⟩)
    (fun v hv => ⟨(hnormL v hv).trans (hnorm0 v hv).symm,hdL v hv,hd0 v hv,hshift v hv⟩)

end CriticalCollapse.BpChainB
