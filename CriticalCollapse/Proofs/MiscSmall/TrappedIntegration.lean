module

public import CriticalCollapse.Proofs.MiscSmall.StepCParameter

@[expose] public section
namespace CriticalCollapse.MiscSmall
open Set Filter BpTsc
open scoped Topology

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L446–465):
the incoming-coordinate integration at the radius threshold. All trace
regularity, the radius-ratio estimate and the normalized differential
inequality are derived from the frozen development and the landed inputs. -/
theorem bpTsc_stepC_integration
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ua u1 ub v1 v2 : ℝ} (hu1 : u1 ∈ Ioo ua ub) (hub : ub ≤ v1) (hv12 : v1 < v2)
    (hstrip : ∀ u ∈ Icc ua u1, ∀ v ∈ Icc v1 v2,
      (u,v) ∈ D ∧ 0 < partialV D r (u,v))
    (hm1 : ∀ u ∈ Icc ua u1, 1 ≤ hawkingMass Λ D Ω r (u,v1))
    (hgap : ∀ u ∈ Icc ua u1, 0 < massDifference Λ D Ω r v1 v2 u)
    (hδ : 0 < relativeWidth r ua v1 v2 ∧ relativeWidth r ua v1 v2 ≤ 1/10)
    (hthreshold : r (u1,v2) = tscEndpoint (relativeWidth r ua v1 v2)*r (ua,v2)) :
    let δ := relativeWidth r ua v1 v2
    let E := eta Λ D Ω r v1 v2
    let X := fun u => r (u,v2)/r (ua,v2)
    (∀ u ∈ Icc ua u1, E ua ≤ tscF δ (X u)+E u*tscWeight δ (X u)) ∧
    tscWeight δ (tscEndpoint δ) ≤ (234/100 : ℝ)*δ^2 ∧
    tscF δ (tscEndpoint δ) ≤
      (δ/4)*(1+(561/100 : ℝ)*δ+(1487/1000 : ℝ)*δ*Real.log (1/δ)) ∧
    E ua ≤ (71/100 : ℝ)*δ ∧ (71/100 : ℝ)*δ < δ := by
  let I := Icc ua u1
  let δ := relativeWidth r ua v1 v2
  let A := r (ua,v1)
  let B := r (ua,v2)
  let E := eta Λ D Ω r v1 v2
  let X := fun u => r (u,v2)/B
  have hδpos : 0 < δ := hδ.1
  have ha : ua ∈ I := ⟨le_rfl,hu1.1.le⟩
  have hb : u1 ∈ I := ⟨hu1.1.le,le_rfl⟩
  have hp1 (u : ℝ) (hu : u ∈ I) := (hstrip u hu v1 ⟨le_rfl,hv12.le⟩).1
  have hp2 (u : ℝ) (hu : u ∈ I) := (hstrip u hu v2 ⟨hv12.le,le_rfl⟩).1
  have hrpos : ∀ u ∈ I, ∀ v ∈ Icc v1 v2, 0 < r (u,v) := by
    intro u hu v hv
    have hz := hd.2.2.2.2.2.2.1 (u,v) (hstrip u hu v hv).1
    apply lt_of_le_of_ne hz.1
    intro hz0
    have he := hz.2.mp hz0.symm
    change u = v at he
    linarith [hu.2,hv.1,hu1.2]
  have hA : 0 < A := hrpos ua ha v1 ⟨le_rfl,hv12.le⟩
  have hB : 0 < B := hrpos ua ha v2 ⟨hv12.le,le_rfl⟩
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hEpos : ∀ u ∈ I, 0 < E u := fun u hu =>
    div_pos (hgap u hu) (mul_pos hL (sq_pos_of_pos (hrpos u hu v2 ⟨hv12.le,le_rfl⟩)))
  have hδid : B = (1+δ)*A := by
    change B = (1+(B/A-1))*A
    field_simp [hA.ne']
    ring
  have hr1 : ContDiffOn ℝ 1 r D :=
    (solution_two hd).2.2.2.1.of_le (by norm_num)
  have hmass := mass_regular hd
  have hrtrace : ContDiffOn ℝ 1 (fun u => r (u,v2)) I :=
    hr1.comp (by fun_prop) (fun u hu => hp2 u hu)
  have hEreg : ContDiffOn ℝ 1 E I := by
    have hm2 := hmass.comp (show ContDiffOn ℝ 1 (fun u : ℝ => (u,v2)) I by fun_prop)
      (fun u hu => hp2 u hu)
    have hm1' := hmass.comp (show ContDiffOn ℝ 1 (fun u : ℝ => (u,v1)) I by fun_prop)
      (fun u hu => hp1 u hu)
    exact (hm2.sub hm1').div (contDiffOn_const.mul (hrtrace.pow 2))
      (fun u hu => mul_ne_zero hL.ne' (pow_ne_zero 2 (hrpos u hu v2 ⟨hv12.le,le_rfl⟩).ne'))
  have hXd : ∀ u ∈ I, HasDerivWithinAt X (partialU D r (u,v2)/B) I u := by
    intro u hu
    exact (traceU_derivative (hr1.differentiableOn one_ne_zero (u,v2) (hp2 u hu))
      (fun t ht => hp2 t ht)).div_const B
  have hXid (u : ℝ) : X u*B = r (u,v2) := div_mul_cancel₀ _ hB.ne'
  have hXa : X ua = 1 := div_self hB.ne'
  have hXb : X u1 = tscEndpoint δ := by
    dsimp [X]
    rw [hthreshold]
    exact mul_div_cancel_right₀ _ hB.ne'
  have hXrange : ∀ u ∈ I, X u ∈ Icc (tscEndpoint δ) 1 := by
    intro u hu
    have hdec1 := incoming_le hd.2.2.2.2.2.1.2.1 hr1 hu.1
      (fun t ht => hp2 t ⟨ht.1,ht.2.trans hu.2⟩)
      (fun t ht => (BpMon4.gt08_duRadiusNegative hd hΛ (hp2 t ⟨ht.1,ht.2.trans hu.2⟩)).le)
    have hdec2 := incoming_le hd.2.2.2.2.2.1.2.1 hr1 hu.2
      (fun t ht => hp2 t ⟨hu.1.trans ht.1,ht.2⟩)
      (fun t ht => (BpMon4.gt08_duRadiusNegative hd hΛ (hp2 t ⟨hu.1.trans ht.1,ht.2⟩)).le)
    constructor
    · rw [← hXb]
      exact div_le_div_of_nonneg_right hdec2 hB.le
    · dsimp [X]
      exact (div_le_one hB).mpr hdec1
  have hratio : ∀ u ∈ I, r (u,v2)/r (u,v1)-1 ≤ δ/tscDen δ (X u) := by
    intro u hu
    have hp := bpTsc_den_pos hδpos (hXrange u hu).1
    have hru := hrpos u hu v1 ⟨le_rfl,hv12.le⟩
    have hw := bpTsc_width_le hd hΛ hu.1 hv12.le (by
      intro t ht v hv
      exact (hstrip t ⟨ht.1,ht.2.trans hu.2⟩ v hv).1)
    have hw' : 0 ≤ δ*A-(r (u,v2)-r (u,v1)) := by
      have hwa : B-A = δ*A := by rw [hδid]; ring
      dsimp [A,B] at hwa
      linarith
    have hid : δ*r (u,v1)-(r (u,v2)-r (u,v1))*tscDen δ (X u) =
        X u*(1+δ)*(δ*A-(r (u,v2)-r (u,v1))) := by
      unfold tscDen
      have he := hXid u
      rw [hδid] at he
      linear_combination -δ*he
    have hs : 0 ≤ X u*(1+δ)*(δ*A-(r (u,v2)-r (u,v1))) :=
      mul_nonneg (mul_nonneg hp.1.le (by linarith)) hw'
    rw [← hid] at hs
    rw [div_sub_one hru.ne',div_le_div_iff₀ hru hp.2]
    linarith
  have hineq : ∀ u ∈ I,
      (-(partialU D r (u,v2)/B)/X u)*
        (tscCoefficient δ (X u)*E u-tscForcing δ (X u)) ≤ derivWithin E I u := by
    intro u hu
    have hp := bpTsc_den_pos hδpos (hXrange u hu).1
    have hr := hrpos u hu v2 ⟨hv12.le,le_rfl⟩
    have hdu := BpMon4.gt08_duRadiusNegative hd hΛ (hp2 u hu)
    have hE := hEpos u hu
    have hpred := (bpTsc_stepC_differentialInequality hd hΛ hu1 hub hv12 hstrip hm1 hgap u hu).2.2.2.2
    have hbound := mul_le_mul_of_nonneg_left (hratio u hu)
      (show 0 ≤ |partialU D r (u,v2)|/r (u,v2)*(E u+1)/4 by positivity)
    have hid1 : E u*(|partialU D r (u,v2)|/(4*r (u,v2)))*
        (8-(1+1/E u)*(r (u,v2)/r (u,v1)-1)) =
        |partialU D r (u,v2)|/r (u,v2)*(2*E u)-
          (|partialU D r (u,v2)|/r (u,v2)*(E u+1)/4)*(r (u,v2)/r (u,v1)-1) := by
      field_simp
      ring
    have hid2 : (-(partialU D r (u,v2)/B)/X u)*
        (tscCoefficient δ (X u)*E u-tscForcing δ (X u)) =
        |partialU D r (u,v2)|/r (u,v2)*(2*E u)-
          (|partialU D r (u,v2)|/r (u,v2)*(E u+1)/4)*(δ/tscDen δ (X u)) := by
      rw [abs_of_neg hdu]
      unfold tscCoefficient tscForcing
      dsimp [X]
      field_simp
      ring
    rw [hid1] at hpred
    rw [hid2]
    exact le_trans (by linarith only [hbound]) hpred
  have hint := bpTsc_integration_param hu1.1 hδpos hXrange hXa
    (fun u hu => (hEreg.differentiableOn one_ne_zero u hu).hasDerivWithinAt) hXd hineq
  have hEnd : E u1 < 1 := by
    have hp := hp2 u1 hb
    have hv := (hstrip u1 hb v2 ⟨hv12.le,le_rfl⟩).2
    have hru := BpMon4.gt08_duRadiusNegative hd hΛ hp
    have hΩ := hd.2.2.2.2.2.1.2.2.2.2.2.1 (u1,v2) hp
    have hreg := (BPIds2.bpIds_regularTrapped_of_nonpos hΩ hru hΛ.le).1.mp hv
    have hmass1 := hm1 u1 hb
    have hrad := hrpos u1 hb v2 ⟨hv12.le,le_rfl⟩
    dsimp [E,eta,massDifference]
    rw [div_lt_one (mul_pos hL (sq_pos_of_pos hrad))]
    linarith
  have hW := bpTsc_weight_endpoint_bound hδ.1 hδ.2
  have hF := bpTsc_F_endpoint_bound hδ.1 hδ.2
  have hEndI := hint u1 hb
  rw [hXb] at hEndI
  have hnum := bpTsc_numeric_final hδ.1 hδ.2 hEnd hW.1.le hW.2 hF hEndI
  exact ⟨hint,hW.2,hF,hnum⟩

end CriticalCollapse.MiscSmall
