module

public import CriticalCollapse.Proofs.BpChainB.FieldGeometry

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology MeasureTheory Model2

/-- BP-PERT-a#edge-identities (K2),:
positive outgoing derivative makes the radius increase from its incoming value. -/
theorem radius_ge_incoming {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u v : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hrv : ∀ t ∈ Icc 0 v, 0 ≤ partialV D r (u,t)) :
    r (u,0) ≤ r (u,v) := by
  have hrc := hs.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg
  have hh := outgoing_primitive_on (f := r) (F := partialV D r) hv hseg
    (fun t ht => hs.2.2.2.1.differentiableOn (by norm_num) _ (hseg t ht)) hrc hdv (fun _ _ => rfl)
  have hn := intervalIntegral.integral_nonneg (μ := volume) hv hrv
  linarith

/-- Graph node BP-PERT-a#edge-identities:
all K1-K4, G0' and E0, conditional on the full BP-BS and exact-representations
conclusions. Incoming matching is deduced from R3-R5 at v=0; no edge identity
or blueshift monotonicity is added as an independent proof-step premise. -/
theorem bpPertA_edgeIdentities_of_inputs {p : ℕ} {L u0 uTop vTop v1 A lam : ℝ}
    (hL : 0 < L) (huTop : uTop ∈ Ico u0 0) (hvTop : 0 ≤ vTop) (hv1 : vTop ≤ v1)
    (D : Set (ℝ × ℝ)) (O0 r0 phi0 Ol rl phil : ℝ × ℝ → ℝ)
    (hb : IsDoubleNullSolution 2 (-L) (Ico u0 0 ×ˢ Icc 0 v1) O0 r0 phi0)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hRD : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ D)
    (hnorm : ∀ u ∈ Ico u0 0, r0 (u,0) = -u / 2)
    (hH1 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < partialV D rl q)
    (hH2 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop,
      (∫ t in (0 : ℝ)..q.2, (renormDvPhi D rl phil (q.1,t) - renormDvPhi (Ico u0 0 ×ˢ Icc 0 v1) r0 phi0 (q.1,t)) ^ 2) ≤
        100 * lam ^ 2 * q.2 ^ (2 * p + 1) * Real.exp (2 * coneB L u0 (Ico u0 0 ×ˢ Icc 0 v1) O0 r0 (q.1,0))) :
    let E := Ico u0 0 ×ˢ Icc 0 v1
    let R := Icc u0 uTop ×ˢ Icc 0 vTop
    let g0 := renormLapse E O0 r0
    let gl := renormLapse D Ol rl
    let theta0 := renormDvPhi E r0 phi0
    let thetal := renormDvPhi D rl phil
    let gamma := fun u => g0 (u,0)
    let b := fun u => coneB L u0 E O0 r0 (u,0)
    let bl := coneB L u0 D Ol rl
    let s := coneS L u0 E O0 r0
    ∀
(hBPBs : (∀ q ∈ E, 1 ≤ hawkingMass (-L) E O0 r0 q ∧ hawkingMass (-L) E O0 r0 q ≤ 1 + L * r0 q ^ 2) ∧
      (∀ u ∈ Ico u0 0, 8 / (L * u ^ 2) ≤ gamma u) ∧
      (∀ q ∈ E, partialV E r0 q = (1 / 2 : ℝ) * Real.exp (-coneB L u0 E O0 r0 q)) ∧
      AntitoneOn (fun u => O0 (u, 0)) (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, Real.exp (-b u) * gamma u = 2 * O0 (u, 0) ∧
        Real.exp (-b u) * gamma u ≤ 2 * A) ∧
      (∀ u ∈ Ico u0 0, 2 * Real.log (u0 / u) ≤ b u ∧ Real.exp (-b u) ≤ (u / u0) ^ 2) ∧
      Tendsto b (𝓝[<] 0) atTop ∧
      (∀ u ∈ Ico u0 0, s u ≤ (|u0| / 4) * b u) ∧
      MonotoneOn s (Ico u0 0) ∧ MonotoneOn b (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, (∫ t in u0..u, |t| * gamma t * Real.exp (b t)) =
        (4 / L) * (Real.exp (b u) - 1)))
    (hBPExact : (∀ q ∈ R,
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
        partialV D rl (u0,v) - partialV E r0 (u0,v) = 0 ∧ thetal (u0,v) - theta0 (u0,v) = lam * v ^ p),
    ∀ q ∈ R,
      (b q.1 ≤ bl q ∧ b q.1 ≤ coneB L u0 E O0 r0 q) ∧
      |q.1| / 2 ≤ rl q ∧ gamma q.1 ≤ gl q ∧
      (∫ t in (0 : ℝ)..q.2, |thetal (q.1,t) - theta0 (q.1,t)|) ≤
        10 * |lam| * q.2 ^ (p + 1) * Real.exp (b q.1) ∧
      (partialV D rl q = (1 / 2) * Real.exp (-bl q) ∧
        partialV D rl q ≤ (1 / 2) * Real.exp (-b q.1)) ∧
      partialU D rl (q.1,0) = partialU E r0 (q.1,0) := by
  dsimp only
  intro hBPBs hBPExact
  let E := Ico u0 0 ×ˢ Icc 0 v1
  let R := Icc u0 uTop ×ˢ Icc 0 vTop
  have hRE : R ⊆ E := fun q hq => ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans hv1⟩
  obtain ⟨_, _, hRv, _⟩ := hBPBs
  have hRv0 : ∀ q ∈ R, 0 < partialV E r0 q := by
    intro q hq
    rw [hRv q (hRE hq)]
    positivity
  have hG0 : ∀ q ∈ R, 0 < renormLapse E O0 r0 q := fun q hq =>
    div_pos (hb.2.2.2.2.2.1 q (hRE hq)) (hRv0 q hq)
  have hGl : ∀ q ∈ R, 0 < renormLapse D Ol rl q := fun q hq =>
    div_pos (hl.2.2.2.2.2.1 q (hRD hq)) (hH1 q hq)
  have hIncoming : ∀ u ∈ Icc u0 uTop, rl (u,0) = r0 (u,0) ∧
      renormLapse D Ol rl (u,0) = renormLapse E O0 r0 (u,0) ∧
      partialU D rl (u,0) = partialU E r0 (u,0) := by
    intro u hu
    have hq : (u,(0 : ℝ)) ∈ R := ⟨hu,le_rfl,hvTop⟩
    obtain ⟨_, _, hR3,hR4,hR5,_⟩ := hBPExact.1 (u,0) hq
    simp only [intervalIntegral.integral_same] at hR3 hR4 hR5
    refine ⟨sub_eq_zero.mp hR3, Real.log_injOn_pos (hGl _ hq) (hG0 _ hq) (sub_eq_zero.mp hR4), sub_eq_zero.mp hR5⟩
  have hRadius : ∀ q ∈ R, |q.1| / 2 ≤ rl q ∧ 0 < rl q ∧ 0 < r0 q := by
    intro q hq
    have hseg : ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ R :=
      fun t ht => ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩
    have hrL := radius_ge_incoming hl hq.2.1 (fun t ht => hRD (hseg t ht))
      (fun t ht => (hH1 _ (hseg t ht)).le)
    have hr0 := radius_ge_incoming hb hq.2.1 (fun t ht => hRE (hseg t ht))
      (fun t ht => (hRv0 _ (hseg t ht)).le)
    have hqu := (hRE hq).1
    rw [(hIncoming q.1 hq.1).1, hnorm q.1 hqu] at hrL
    rw [hnorm q.1 hqu] at hr0
    have hsign : 0 < -q.1 / 2 := by linarith [hqu.2]
    refine ⟨?_,hsign.trans_le hrL,hsign.trans_le hr0⟩
    simpa only [abs_of_neg hqu.2] using hrL
  have htL := theta_continuousOn hl hRD (fun q hq => (hH1 q hq).ne')
  have ht0 := theta_continuousOn hb hRE (fun q hq => (hRv0 q hq).ne')
  intro q hq
  have hSub : ∀ t ∈ Icc u0 q.1, ∀ z ∈ Icc 0 q.2, (t,z) ∈ R := fun t ht z hz =>
    ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hz.1,hz.2.trans hq.2.2⟩
  have hedge0 : partialV E r0 (u0,q.2) = 1 / 2 := by
    have hh := hRv (u0,q.2) (hRE ⟨⟨le_rfl,huTop.1⟩,hq.2⟩)
    simpa only [coneB,intervalIntegral.integral_same,neg_zero,Real.exp_zero,mul_one] using hh
  have hedge : partialV D rl (u0,q.2) = 1 / 2 := by
    have hh := (hBPExact.2 q.2 hq.2).2.1
    rw [hedge0] at hh
    linarith
  obtain ⟨hbl,hdv,hupper⟩ := bpPertA_edge_blueshift hl hL.le hq.1.1 hq.2.1
    (fun t ht z hz => hRD (hSub t ht z hz))
    (fun t ht z hz => (hRadius _ (hSub t ht z hz)).2.1)
    (fun t ht z hz => hH1 _ (hSub t ht z hz))
    (fun t ht => ⟨(hIncoming t ⟨ht.1,ht.2.trans hq.1.2⟩).1,
      (hIncoming t ⟨ht.1,ht.2.trans hq.1.2⟩).2.1⟩) hedge
  have hbg := blueshift_outgoing_lower hb hL.le hq.1.1 hq.2.1
    (fun t ht z hz => hRE (hSub t ht z hz))
    (fun t ht z hz => (hRadius _ (hSub t ht z hz)).2.2)
    (fun t ht z hz => hRv0 _ (hSub t ht z hz))
  have hgm := (outgoing_regular_monotonicities hl hq.2.1
    (fun t ht => hRD (hSub q.1 ⟨hq.1.1,le_rfl⟩ t ht))
    (fun t ht => (hRadius _ (hSub q.1 ⟨hq.1.1,le_rfl⟩ t ht)).2.1)
    (fun t ht => hH1 _ (hSub q.1 ⟨hq.1.1,le_rfl⟩ t ht))).2.1
  rw [(hIncoming q.1 hq.1).2.1] at hgm
  have hK4 := bpPertA_edge_K4 p hq.2.1
    ((htL.sub ht0).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hSub q.1 ⟨hq.1.1,le_rfl⟩ t ht)) (hH2 q hq)
  exact ⟨⟨hbl,hbg⟩,(hRadius q hq).1,hgm,hK4,⟨hdv,hupper⟩,(hIncoming q.1 hq.1).2.2⟩

end CriticalCollapse.BpChainB
