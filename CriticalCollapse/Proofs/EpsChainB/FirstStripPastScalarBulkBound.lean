module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastScalarBulk
public import CriticalCollapse.Proofs.Prio12.FirstStripJScalarBulk
public import CriticalCollapse.Proofs.Loc4b.D1Unique
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory NCData Elem Prio12

/-- RR-64-B1 (RR-64-B §3.3, L.1601). On a covered perturbed past,
the physical scalar product obeys the uniform bulk bound from the two error
energies and the first derivative estimates for the scalar approximation.
The proof identifies the two integrals using the exact within-domain jets. -/
theorem firstStrip_pastScalarBulkBound {n Λ M : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {c eps uIn : ℝ}, 0 < eps →
      let a := (cEps c eps)^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-a*(a+1)
      let K := (curveCoeffEps c Λ eps)^b
      let t := uEps eps
      let S₀ : Set (ℝ × ℝ) := {z : ℝ × ℝ | z ∈ regionIIEps uIn t c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps t}
      ∀ {D : Set (ℝ × ℝ)}, D ⊆ S₀ →
      let E : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => (z.1,negativePowerChart b z.2)) '' D
      let v := negativePowerChart b⁻¹
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun V : ℝ => -(|V|/K)^(1/β)
      3/4 ≤ a → a < 1 → 15/4 ≤ m → m ≤ n →
      ∀ {Ω r φ Φ : ℝ × ℝ → ℝ}, IsDoubleNullSolution 2 Λ D Ω r φ →
      ContDiffOn ℝ 2 Φ E →
      let P := φ ∘ (fun z : ℝ × ℝ => (z.1,v z.2))
      let ψ := fun z => P z-Φ z
      let f := partialU E ψ
      let g := partialV E ψ
      ∀ p ∈ E, |p.1| ≤ 1 →
      let Q := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
      Q ⊆ E →
      (∀ z ∈ Q, |partialU E Φ z| ≤ M*|z.1|⁻¹ ∧
        |partialV E Φ z| ≤ M*(|z.1|^(-(1/2:ℝ))*|z.2|^(m-1))) →
      (∫ z in Q, |z.1|⁻¹*(g z)^2) ≤ |p.1|^(2+(4*m-1)/(8*m^2)) →
      (∀ V ∈ Icc (VC p.1) p.2, (∫ u in p.1..uC V, |u|^a*(f (u,V))^2) ≤
         |p.1|^((5*m-1)/(4*m^2))) →
      (∫ s in p.1..uCurve (cEps c eps) Λ (v p.2), ∫ y in vCurveEps c Λ eps s..v p.2,
        |partialU D φ (s,y)*partialV D φ (s,y)|) ≤ C*|p.1|^β := by
  obtain ⟨C,hC,H⟩ := rr64b1_realJScalarBulk hn (Kmax := max 1 (|Λ|^2))
    (le_max_left _ _) hM
  refine ⟨C,hC,?_⟩
  intro c eps uIn he a b m β K t S₀ D hDS E v VC uC ha ha1 hm hmn Ω r φ Φ hSol hΦ
    P ψ f g p hp hp1 Q hQE hGrad hA1 hA2
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [ha])
  have hb : 0 < b := sub_pos.mpr ha1
  have hIndex : 2*m*(1-a) = 1 := by change 2*(1/(2*b))*b = 1; field_simp [hb.ne']
  have ht := uEps_neg he
  obtain ⟨hK,hKb⟩ := firstStripPower_coefficient_uniform hΛ ha ha1
  let S := {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ t ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ VC t}
  have hE : (fun z : ℝ × ℝ => (z.1,negativePowerChart b z.2)) '' S₀ = S :=
    firstStripPower_eq_realFirstStrip hΛ hce ha1 ht
  have hpS : p ∈ S := hE ▸ image_mono hDS hp
  have hβ : 0 < β := by
    rw [show β = (1-a)*(a+2) by dsimp [β]; ring]
    exact mul_pos hb (by linarith only [ha])
  obtain ⟨x,⟨hx,hCurve⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hpS
  have hTop : uC p.2 = x := strip2B_realFirstStripMatchingTime hK hβ (hx.2.trans_lt ht) hCurve
  have hNeg (z : ℝ × ℝ) (hz : z ∈ D) : z.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he hce z (hDS hz)
  have hPowerSol := (negativePowerChart_solution_iff hb hNeg 2).2 hSol
  have hUnique := hPowerSol.2.1
  have hP : ContDiffOn ℝ 2 P E := hPowerSol.2.2.2.2.1
  have hψ : ContDiffOn ℝ 2 ψ E := hP.sub hΦ
  have hf : ContinuousOn f Q :=
    (DoubleNull.contDiffOn_partialU (n := 1) hψ hUnique).continuousOn.mono hQE
  have hg : ContinuousOn g Q :=
    (DoubleNull.contDiffOn_partialV (n := 1) hψ hUnique).continuousOn.mono hQE
  have hUΦ := (DoubleNull.contDiffOn_partialU (n := 1) hΦ hUnique).continuousOn.mono hQE
  have hVΦ := (DoubleNull.contDiffOn_partialV (n := 1) hΦ hUnique).continuousOn.mono hQE
  have hvCurve : v p.2 = vCurveEps c Λ eps x := by
    have hV := firstStripPower_matchingCurve hΛ hce x
    change negativePowerChart b (vCurveEps c Λ eps x) = -(K*|x|^β) at hV
    rw [hCurve] at hV
    rw [← hV]
    exact negativePowerChart_inverse hb.ne' (vCurveEps_neg c Λ eps x hΛ hce (hx.2.trans_lt ht))
  have hTime : uCurve (cEps c eps) Λ (v p.2) = uC p.2 := by
    rw [hvCurve, Eps290.vCurveEps_eq_vCurve, hTop]
    exact Riid288.uCurve_vCurve (sq_pos_of_ne_zero hce) hΛ (hx.2.trans_lt ht)
  rw [hTime,firstStrip_pastScalarBulk hΛ he hce ha1 hDS hSol p hp hQE]
  have heq :
      (∫ z in Q, |partialU E P z*partialV E P z|) =
        ∫ z in Q, |(partialU E Φ z+f z)*(partialV E Φ z+g z)| := by
    apply setIntegral_congr_fun
      ((strip2B_realFirstStripFubini ht hK hβ hpS hf).2.2.2.2.measurableSet)
    intro z hz
    have hU := Loc4b.partialU_sub hUnique (hP.differentiableOn (by norm_num))
      (hΦ.differentiableOn (by norm_num)) (hQE hz)
    have hV := Loc4b.partialV_sub hUnique (hP.differentiableOn (by norm_num))
      (hΦ.differentiableOn (by norm_num)) (hQE hz)
    change f z = partialU E P z-partialU E Φ z at hU
    change g z = partialV E P z-partialV E Φ z at hV
    have eU : partialU E Φ z+f z = partialU E P z := by linarith only [hU]
    have eV : partialV E Φ z+g z = partialV E P z := by linarith only [hV]
    change |partialU E P z*partialV E P z| = |(partialU E Φ z+f z)*(partialV E Φ z+g z)|
    rw [eU,eV]
  rw [heq]
  exact H hm hmn hIndex hK hKb ht hpS hp1 hf hg hUΦ hVΦ hGrad hA1 hA2

end CriticalCollapse.EpsChainB
