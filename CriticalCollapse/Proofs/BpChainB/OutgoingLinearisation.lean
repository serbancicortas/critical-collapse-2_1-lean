module

public import CriticalCollapse.Proofs.BpChainB.LinearisationAlgebra
public import CriticalCollapse.Proofs.BpChainB.ExactRepresentations

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC#gronwall-linearisation,:
the outgoing representations give Z <= C int (X+Z), for one constant on K.
All compact field bounds and positive lapse bounds are obtained internally;
the exact-representations predecessor includes all R1-R6 and edge clauses. -/
theorem bpPertLoc_outgoing_linearisation {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {p : ℕ} {L u0 uTop vTop rho lam : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hu : u0 ≤ uTop) (hvTop : 0 ≤ vTop) (hrho : 0 < rho)
    (hKD : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ D)
    (hKE : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ E)
    (hrvl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < partialV D rl q)
    (hrv0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < partialV E r0 q)
    (hrl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, rho ≤ rl q)
    (hr0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, rho ≤ r0 q) :
    let R := Icc u0 uTop ×ˢ Icc 0 vTop
    let g0 := renormLapse E O0 r0
    let gl := renormLapse D Ol rl
    let theta0 := renormDvPhi E r0 phi0
    let thetal := renormDvPhi D rl phil
    let bl := coneB L u0 D Ol rl
    ∀ (hBPExact : (∀ q ∈ R,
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
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Icc 0 vTop,
      localZ u0 uTop E D O0 r0 phi0 Ol rl phil v ≤
        C * ∫ t in (0 : ℝ)..v, (localX u0 uTop E D r0 phi0 rl phil t +
          localZ u0 uTop E D O0 r0 phi0 Ol rl phil t) := by
  dsimp only
  intro hBPExact
  let K := Icc u0 uTop ×ˢ Icc 0 vTop
  let X := localX u0 uTop E D r0 phi0 rl phil
  let Z := localZ u0 uTop E D O0 r0 phi0 Ol rl phil
  have hmax := bpPertLoc_maxima hl hb hu hKD hKE
    (fun q hq => (hrvl q hq).ne') (fun q hq => (hrv0 q hq).ne')
  have hX := hmax.1
  have hZ := hmax.2.1
  have hXZ : ContinuousOn (fun v => X v + Z v) (Icc 0 vTop) := hX.add hZ
  have hrcL := hl.2.2.2.1.continuousOn.mono hKD
  have hrc0 := hb.2.2.2.1.continuousOn.mono hKE
  have hgcL := gamma_continuousOn hl hKD (fun q hq => (hrvl q hq).ne')
  have hgc0 := gamma_continuousOn hb hKE (fun q hq => (hrv0 q hq).ne')
  have htcL := theta_continuousOn hl hKD (fun q hq => (hrvl q hq).ne')
  have htc0 := theta_continuousOn hb hKE (fun q hq => (hrv0 q hq).ne')
  have hvcL := (DoubleNull.contDiffOn_partialV (n := 1) (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.mono hKD
  have hvc0 := (DoubleNull.contDiffOn_partialV (n := 1) (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.mono hKE
  have hucL := (DoubleNull.contDiffOn_partialU (n := 1) (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.mono hKD
  have huc0 := (DoubleNull.contDiffOn_partialU (n := 1) (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.mono hKE
  let H := fun q : ℝ × ℝ => |rl q| + |r0 q| + |renormLapse D Ol rl q| + |renormLapse E O0 r0 q| + |renormDvPhi D rl phil q| + |renormDvPhi E r0 phi0 q| + |partialV D rl q| + |partialV E r0 q| + |partialU D rl q| + |partialU E r0 q|
  have hHC : ContinuousOn H K := (((((((((hrcL.abs).add hrc0.abs).add hgcL.abs).add hgc0.abs).add htcL.abs).add htc0.abs).add hvcL.abs).add hvc0.abs).add hucL.abs).add huc0.abs
  obtain ⟨B0,hB0⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hHC
  let B := max 1 B0
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hbound : ∀ q ∈ K, H q ≤ B := fun q hq => (hB0 (mem_image_of_mem _ hq)).trans (le_max_right _ _)
  have hb0 : ∀ q ∈ K, |rl q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (renormDvPhi D rl phil q),abs_nonneg (renormDvPhi E r0 phi0 q),abs_nonneg (partialV D rl q),abs_nonneg (partialV E r0 q),abs_nonneg (partialU D rl q),abs_nonneg (partialU E r0 q)]
  have hb1 : ∀ q ∈ K, |r0 q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (renormDvPhi D rl phil q),abs_nonneg (renormDvPhi E r0 phi0 q),abs_nonneg (partialV D rl q),abs_nonneg (partialV E r0 q),abs_nonneg (partialU D rl q),abs_nonneg (partialU E r0 q)]
  have hb2 : ∀ q ∈ K, |renormLapse D Ol rl q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (renormDvPhi D rl phil q),abs_nonneg (renormDvPhi E r0 phi0 q),abs_nonneg (partialV D rl q),abs_nonneg (partialV E r0 q),abs_nonneg (partialU D rl q),abs_nonneg (partialU E r0 q)]
  have hb3 : ∀ q ∈ K, |renormLapse E O0 r0 q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormDvPhi D rl phil q),abs_nonneg (renormDvPhi E r0 phi0 q),abs_nonneg (partialV D rl q),abs_nonneg (partialV E r0 q),abs_nonneg (partialU D rl q),abs_nonneg (partialU E r0 q)]
  have hb4 : ∀ q ∈ K, |renormDvPhi D rl phil q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (renormDvPhi E r0 phi0 q),abs_nonneg (partialV D rl q),abs_nonneg (partialV E r0 q),abs_nonneg (partialU D rl q),abs_nonneg (partialU E r0 q)]
  have hb5 : ∀ q ∈ K, |renormDvPhi E r0 phi0 q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (renormDvPhi D rl phil q),abs_nonneg (partialV D rl q),abs_nonneg (partialV E r0 q),abs_nonneg (partialU D rl q),abs_nonneg (partialU E r0 q)]
  have hb6 : ∀ q ∈ K, |partialV D rl q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (renormDvPhi D rl phil q),abs_nonneg (renormDvPhi E r0 phi0 q),abs_nonneg (partialV E r0 q),abs_nonneg (partialU D rl q),abs_nonneg (partialU E r0 q)]
  have hb7 : ∀ q ∈ K, |partialV E r0 q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (renormDvPhi D rl phil q),abs_nonneg (renormDvPhi E r0 phi0 q),abs_nonneg (partialV D rl q),abs_nonneg (partialU D rl q),abs_nonneg (partialU E r0 q)]
  have hb8 : ∀ q ∈ K, |partialU D rl q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (renormDvPhi D rl phil q),abs_nonneg (renormDvPhi E r0 phi0 q),abs_nonneg (partialV D rl q),abs_nonneg (partialV E r0 q),abs_nonneg (partialU E r0 q)]
  have hb9 : ∀ q ∈ K, |partialU E r0 q| ≤ B := by
    intro q hq
    have hh := hbound q hq
    dsimp only [H] at hh
    linarith only [hh,abs_nonneg (rl q),abs_nonneg (r0 q),abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormLapse E O0 r0 q),abs_nonneg (renormDvPhi D rl phil q),abs_nonneg (renormDvPhi E r0 phi0 q),abs_nonneg (partialV D rl q),abs_nonneg (partialV E r0 q),abs_nonneg (partialU D rl q)]
  let Cq := B^2/(2*rho)+B^3/(2*rho^2)
  let C := 1 + 2*B^3 + |L|/2*B^2 + Cq
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro v hv
  let J := ∫ t in (0 : ℝ)..v, (X t+Z t)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hv.1
    (fun t ht => add_nonneg (hmax.2.2 t ⟨ht.1,ht.2.trans hv.2⟩).1.1
      (hmax.2.2 t ⟨ht.1,ht.2.trans hv.2⟩).1.2)
  have hpoint : ∀ u ∈ Icc u0 uTop,
      |rl (u,v)-r0 (u,v)| + |renormLapse D Ol rl (u,v)-renormLapse E O0 r0 (u,v)| +
        |partialU D rl (u,v)-partialU E r0 (u,v)| +
        |Real.sqrt (rl (u,v))*partialU D phil (u,v)-Real.sqrt (r0 (u,v))*partialU E phi0 (u,v)| ≤ C*J := by
    intro u hu'
    have hq : (u,v) ∈ K := ⟨hu',hv⟩
    have hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ K := fun t ht => ⟨hu',ht.1,ht.2.trans hv.2⟩
    have htrace : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F K →
        ContinuousOn (fun t => F (u,t)) (Icc 0 v) := fun h =>
      h.comp (continuous_const.prodMk continuous_id).continuousOn hseg
    have hztrace : ContinuousOn (fun t => X t+Z t) (Icc 0 v) := hXZ.mono (Icc_subset_Icc_right hv.2)
    have hxz : ∀ t ∈ Icc 0 v,
        (|renormDvPhi D rl phil (u,t)-renormDvPhi E r0 phi0 (u,t)|+
          |partialV D rl (u,t)-partialV E r0 (u,t)| ≤ X t) ∧
        (|rl (u,t)-r0 (u,t)|+|renormLapse D Ol rl (u,t)-renormLapse E O0 r0 (u,t)|+
          |partialU D rl (u,t)-partialU E r0 (u,t)|+
          |Real.sqrt (rl (u,t))*partialU D phil (u,t)-Real.sqrt (r0 (u,t))*partialU E phi0 (u,t)| ≤ Z t) :=
      fun t ht => (hmax.2.2 t ⟨ht.1,ht.2.trans hv.2⟩).2 u hu'
    obtain ⟨_,_,hR3,hR4,hR5,hR6⟩ := hBPExact.1 (u,v) hq
    have h3 : |rl (u,v)-r0 (u,v)| ≤ J := by
      rw [hR3]
      simpa only [one_mul,Pi.sub_apply,J] using abs_integral_le_weight (c := 1) hv.1
        (htrace (hvcL.sub hvc0)) hztrace (fun t ht => by
          have hm := hxz t ht
          have hn := (hmax.2.2 t ⟨ht.1,ht.2.trans hv.2⟩).1.2
          simp only [Pi.sub_apply,one_mul]
          linarith only [hm.1,hn,abs_nonneg (renormDvPhi D rl phil (u,t)-renormDvPhi E r0 phi0 (u,t))])
    have h4log : |Real.log (renormLapse D Ol rl (u,v))-Real.log (renormLapse E O0 r0 (u,v))| ≤ 2*B^2*J := by
      rw [hR4]
      apply abs_integral_le_weight hv.1 (htrace (((htcL.pow 2).mul hvcL).sub ((htc0.pow 2).mul hvc0))) hztrace
      intro t ht
      have htK := hseg t ht
      have hh := triple_product_difference_le hB (hb4 _ htK) (hb6 _ htK) (hb5 _ htK) (hb5 _ htK)
        (a := renormDvPhi D rl phil (u,t)) (f := partialV E r0 (u,t))
      simp only [← pow_two] at hh
      have hm := hxz t ht
      have hn := (hmax.2.2 t ⟨ht.1,ht.2.trans hv.2⟩).1.2
      have hs : |renormDvPhi D rl phil (u,t)-renormDvPhi E r0 phi0 (u,t)|+
          |renormDvPhi D rl phil (u,t)-renormDvPhi E r0 phi0 (u,t)|+
          |partialV D rl (u,t)-partialV E r0 (u,t)| ≤ 2*(X t+Z t) := by
        linarith only [hm.1,hn,abs_nonneg (partialV D rl (u,t)-partialV E r0 (u,t))]
      exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg B)])
    have h4 : |renormLapse D Ol rl (u,v)-renormLapse E O0 r0 (u,v)| ≤ 2*B^3*J := by
      have hgl : 0 < renormLapse D Ol rl (u,v) := div_pos (hl.2.2.2.2.2.1 _ (hKD hq)) (hrvl _ hq)
      have hg0 : 0 < renormLapse E O0 r0 (u,v) := div_pos (hb.2.2.2.2.2.1 _ (hKE hq)) (hrv0 _ hq)
      have hm : max (renormLapse D Ol rl (u,v)) (renormLapse E O0 r0 (u,v)) ≤ B :=
        max_le ((le_abs_self _).trans (hb2 _ hq)) ((le_abs_self _).trans (hb3 _ hq))
      have hh := (lapse_difference_le_log hgl hg0).trans
        (mul_le_mul hm h4log (abs_nonneg _) hB)
      nlinarith only [hh]
    have h5 : |partialU D rl (u,v)-partialU E r0 (u,v)| ≤ (|L|/2*B^2)*J := by
      rw [hR5]
      apply abs_integral_le_weight hv.1
        (htrace ((((hrcL.const_mul (-(L/2))).mul hgcL).mul hvcL).sub
          (((hrc0.const_mul (-(L/2))).mul hgc0).mul hvc0))) hztrace
      intro t ht
      have htK := hseg t ht
      have hh := triple_product_difference_le hB (hb2 _ htK) (hb6 _ htK) (hb1 _ htK) (hb3 _ htK)
        (a := rl (u,t)) (f := partialV E r0 (u,t))
      have hm := hxz t ht
      have hs : |rl (u,t)-r0 (u,t)|+|renormLapse D Ol rl (u,t)-renormLapse E O0 r0 (u,t)|+
          |partialV D rl (u,t)-partialV E r0 (u,t)| ≤ X t+Z t := by
        linarith only [hm.1,hm.2,
          abs_nonneg (renormDvPhi D rl phil (u,t)-renormDvPhi E r0 phi0 (u,t)),
          abs_nonneg (partialU D rl (u,t)-partialU E r0 (u,t)),
          abs_nonneg (Real.sqrt (rl (u,t))*partialU D phil (u,t)-Real.sqrt (r0 (u,t))*partialU E phi0 (u,t))]
      have hm' := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg B)))
        (show 0 ≤ |L|/2 by positivity)
      have he : -(L/2)*rl (u,t)*renormLapse D Ol rl (u,t)*partialV D rl (u,t)-
          (-(L/2)*r0 (u,t)*renormLapse E O0 r0 (u,t)*partialV E r0 (u,t)) =
          -(L/2)*(rl (u,t)*renormLapse D Ol rl (u,t)*partialV D rl (u,t)-
            r0 (u,t)*renormLapse E O0 r0 (u,t)*partialV E r0 (u,t)) := by ring
      dsimp only [Pi.mul_apply,Pi.sub_apply]
      rw [he,abs_mul,abs_neg,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      simpa only [mul_assoc] using hm'
    have h6 : |Real.sqrt (rl (u,v))*partialU D phil (u,v)-Real.sqrt (r0 (u,v))*partialU E phi0 (u,v)| ≤ Cq*J := by
      rw [hR6,abs_neg]
      apply abs_integral_le_weight hv.1
        (htrace ((((hucL.mul hvcL).mul htcL).div (hrcL.const_mul 2)
          (fun q hq => mul_ne_zero (by norm_num) (hrho.trans_le (hrl _ hq)).ne')).sub
          (((huc0.mul hvc0).mul htc0).div (hrc0.const_mul 2)
            (fun q hq => mul_ne_zero (by norm_num) (hrho.trans_le (hr0 _ hq)).ne')))) hztrace
      intro t ht
      have htK := hseg t ht
      have hh := triple_quotient_difference_le hrho (hrl _ htK) (hr0 _ htK) hB
        (hb6 _ htK) (hb4 _ htK) (hb9 _ htK) (hb7 _ htK) (hb5 _ htK)
        (a := partialU D rl (u,t))
      have hm := hxz t ht
      have hs : |partialU D rl (u,t)-partialU E r0 (u,t)|+
          |partialV D rl (u,t)-partialV E r0 (u,t)|+
          |renormDvPhi D rl phil (u,t)-renormDvPhi E r0 phi0 (u,t)|+|rl (u,t)-r0 (u,t)| ≤ X t+Z t := by
        linarith only [hm.1,hm.2,abs_nonneg (renormLapse D Ol rl (u,t)-renormLapse E O0 r0 (u,t)),
          abs_nonneg (Real.sqrt (rl (u,t))*partialU D phil (u,t)-Real.sqrt (r0 (u,t))*partialU E phi0 (u,t))]
      exact hh.trans (mul_le_mul_of_nonneg_left hs hCq)
    dsimp only [C]
    linarith only [h3,h4,h5,h6]
  apply csSup_le
  · exact ⟨_,mem_image_of_mem _ (show u0 ∈ Icc u0 uTop from ⟨le_rfl,hu⟩)⟩
  · rintro x ⟨u,hu',rfl⟩
    exact hpoint u hu'

end CriticalCollapse.BpChainB
