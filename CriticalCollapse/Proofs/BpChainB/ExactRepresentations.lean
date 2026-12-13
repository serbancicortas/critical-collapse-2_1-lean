module

public import CriticalCollapse.Proofs.BpChainB.IncomingRepresentations
public import CriticalCollapse.Proofs.BpChainB.OutgoingRepresentations

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Model2

/-- BP-PERT-LOC#exact-representations,:
all six representations and all outgoing-edge identities on the actual closed
rectangle. The input matching clauses are exactly the boundary data used by
the source proof; deriving them from full BP-RED in the bar gauge is separate. -/
theorem exact_representations_on_rectangle {p : ℕ} {L u0 uTop vTop lam : ℝ}
    {D E : Set (ℝ × ℝ)} {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ}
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
    (hmatch : ∀ u ∈ Icc u0 uTop, rl (u,0) = r0 (u,0) ∧
      renormLapse D Ol rl (u,0) = renormLapse E O0 r0 (u,0) ∧
      partialU D rl (u,0) = partialU E r0 (u,0) ∧
      Real.sqrt (rl (u,0)) * partialU D phil (u,0) = Real.sqrt (r0 (u,0)) * partialU E phi0 (u,0))
    (hdata : ∀ v ∈ Icc 0 vTop, rl (u0,v) = r0 (u0,v) ∧
      partialV D rl (u0,v) = 1 / 2 ∧ partialV E r0 (u0,v) = 1 / 2 ∧
      renormDvPhi D rl phil (u0,v) - renormDvPhi E r0 phi0 (u0,v) = lam * v ^ p) :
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
  dsimp only
  constructor
  · intro q hq
    have hIn : ∀ t ∈ Icc u0 q.1, (t,q.2) ∈ Icc u0 uTop ×ˢ Icc 0 vTop :=
      fun t ht => ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hq.2⟩
    have hOut : ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ Icc u0 uTop ×ˢ Icc 0 vTop :=
      fun t ht => ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩
    obtain ⟨hmr,hmg,hmdu,hmp⟩ := hmatch q.1 hq.1
    refine ⟨bpPertLoc_theta_representation p hl hb hq.1.1
      (fun t ht => hKD (hIn t ht)) (fun t ht => hKE (hIn t ht))
      (fun t ht => hrl _ (hIn t ht)) (fun t ht => hr0 _ (hIn t ht))
      (fun t ht => (hrvl _ (hIn t ht)).ne') (fun t ht => (hrv0 _ (hIn t ht)).ne') (hdata q.2 hq.2).2.2.2,
      bpPertLoc_radius_ratio hl hb hq.1.1
        (fun t ht => hKD (hIn t ht)) (fun t ht => hKE (hIn t ht))
        (fun t ht => (hrvl _ (hIn t ht)).ne') (fun t ht => (hrv0 _ (hIn t ht)).ne')
        ⟨(hdata q.2 hq.2).2.1,(hdata q.2 hq.2).2.2.1⟩,
      bpPertLoc_radius_representation hl hb hq.2.1
        (fun t ht => hKD (hOut t ht)) (fun t ht => hKE (hOut t ht)) hmr,
      bpPertLoc_logGamma_representation hl hb hq.2.1
        (fun t ht => hKD (hOut t ht)) (fun t ht => hKE (hOut t ht))
        (fun t ht => hrl _ (hOut t ht)) (fun t ht => hr0 _ (hOut t ht))
        (fun t ht => hrvl _ (hOut t ht)) (fun t ht => hrv0 _ (hOut t ht)) hmg,
      bpPertLoc_duRadius_representation hl hb hq.2.1
        (fun t ht => hKD (hOut t ht)) (fun t ht => hKE (hOut t ht))
        (fun t ht => hPiD (hOut t ht)) (fun t ht => hPiE (hOut t ht))
        (fun t ht => (hrvl _ (hOut t ht)).ne') (fun t ht => (hrv0 _ (hOut t ht)).ne') hmdu,
      bpPertLoc_sqrtDuPhi_representation hl hb hq.2.1
        (fun t ht => hKD (hOut t ht)) (fun t ht => hKE (hOut t ht))
        (fun t ht => hPiD (hOut t ht)) (fun t ht => hPiE (hOut t ht))
        (fun t ht => hrl _ (hOut t ht)) (fun t ht => hr0 _ (hOut t ht))
        (fun t ht => (hrvl _ (hOut t ht)).ne') (fun t ht => (hrv0 _ (hOut t ht)).ne') hmp⟩
  · intro v hv
    obtain ⟨hr,hdl,hd0,ht⟩ := hdata v hv
    exact ⟨sub_eq_zero.mpr hr,by rw [hdl,hd0,sub_self],ht⟩

end CriticalCollapse.BpChainB
