module

public import CriticalCollapse.Proofs.NonColl.RealA3
public import CriticalCollapse.Proofs.RiiOwnerA.OutgoingSlice
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Riixi300 RiiOwnerA

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, source L.1626–1629):
the outgoing radius derivative obeys the real relative model estimate
and improves A4 by the factor one half on the actual bootstrap region. -/
theorem l94Audit_realImproveA4Final {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let RI := regionI c Λ uIn
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w := fun p : ℝ × ℝ => (p.1,RiiX2.inverseVChart m p.2)
      let ψ := fun q : ℝ × ℝ => φ (w q) - φa (w q)
      let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let b : ℝ → ℝ := fun W => uCurve c Λ (RiiX2.inverseVChart m W)
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' Rii283.regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (a p.1) V, (∫ t in p.1..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₂)) →
      ∀ p ∈ E,
        (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
          partialV D r p = dvRA c Λ p * (1 + e)) ∧
        |partialV D r p - dvRA c Λ p| ≤
          (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
            (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  intro m
  obtain ⟨UG, hUG, Cg, hCg, HG⟩ := l94Audit_realImproveA3 hc hc1 hΛ A hA
  obtain ⟨UP, hUP, gl, hgl, gh, hgh, dl, hdl, dh, hdh, Cr, hCr, Cu, hCu, HP⟩ :=
    l94Audit_realPreliminary hc hc1 hΛ A hA
  obtain ⟨UC, hUC, HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  let q := c ^ 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  have hq1 : q < 1 := hc1
  let β := 2 - alphaC c
  have hβ : 0 < β := by
    dsimp [β,alphaC]
    nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
  let UR := Riabc272.bootstrapThreshold Λ q (R1fu287.r1fK c |Λ|)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1
    (by simpa only [R1fu287.r1fK, Riid288.curveK] using Riid288.curveK_pos c hΛ)
  let CL : ℝ := 4 * (A + 1 / (2 * (q + 2))) +
    2 * (q + 2) * (Cg * (1 / 2 + Cr) + Cr) / β
  have hCL : 0 < CL := by dsimp [CL]; positivity
  let C := 2 * CL
  have hC : 0 < C := by dsimp [C]; positivity
  let k : ℝ := 1 / 2 * (4 : ℝ) ^ (-2 * q - 1 / 2) * (|Λ| / (q + 2))
  let Cd := 1 / 2 + k
  have hk : 0 < k := by dsimp [k]; have hL := abs_pos.mpr hΛ.ne; positivity
  have hCd : 0 < Cd := by dsimp [Cd]; positivity
  obtain ⟨UA, hUA, HA⟩ := Riia291.power_absorb (a := 0) (b := β) hβ hA (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨UL, hUL, HL⟩ := Riia291.power_absorb (a := 0) (b := β) hβ hCL one_pos
  obtain ⟨UI, hUI, HI⟩ := Riia291.power_absorb (a := β / 2) (b := β) (by linarith) (mul_pos hC hCd)
    (by norm_num : (0 : ℝ) < 1 / 2)
  let U := min 1 (min UG (min UP (min UR (min UC (min UA (min UL UI))))))
  have hU : 0 < U := lt_min one_pos (lt_min hUG (lt_min hUP (lt_min hUR (lt_min hUC (lt_min hUA (lt_min hUL hUI))))))
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hDataRI hBoot θC φC φa w ψ a b δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have hβeq : 2 - alphaC c = β := rfl
  have hU1 : U ≤ 1 := min_le_left _ _
  have hUG' : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have hUP' : U ≤ UP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUR' : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUC' : U ≤ UC := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hUA' : U ≤ UA := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hUL' : U ≤ UL := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hUI' : U ≤ UI := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have hcut : |uIn| ≤ UR := by rw [abs_of_neg huIn.2]; linarith only [huIn.1,hUR']
  have hRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hcut
  have hcurve := HC uIn huC Ω2 r φ hDataRI
  have hData : HasCurveCData c Λ uIn D A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hSol hRI subset_union_left (fun p hp => (hcurve p hp).1) hDataRI
  have HPre := HP uIn huP uTilde vTilde hTilde D Ω2 r φ
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact subset_union_right) hSol hData
    (fun p hp => by
      rw [Rii283.regionIIUVRect_eq_sourceSet] at hp
      simpa only [Real.rpow_two] using (hBoot p hp).1)
    (fun p hp => by
      rw [Rii283.regionIIUVRect_eq_sourceSet] at hp
      exact (hBoot p hp).2)
  have hPre' (p : ℝ × ℝ) (hp : p ∈ E) :=
    HPre p (show p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde by
      rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hp)
  have hpos (p : ℝ × ℝ) (hp : p ∈ E) : 0 < partialV D r p :=
    (by positivity : 0 < dl * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))).trans_le (hPre' p hp).2.1.1
  have HG' := HG uIn huG Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  intro p hp
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hxU : |p.1| ≤ U := by rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1, huIn.1]
  have haSmall : A * |p.1| ^ (2 - alphaC c) ≤ 1 / 4 := by
    simpa only [Real.rpow_zero, mul_one, hβeq] using HA |p.1| hx (hxU.trans hUA')
  have hlSmall : CL * |p.1| ^ β ≤ 1 := by
    simpa only [Real.rpow_zero, mul_one] using HL |p.1| hx (hxU.trans hUL')
  obtain ⟨e, he, hEq⟩ := outgoing_radius_relative_on_slice hcn hc hc1 hΛ
    hA.le hCr.le hCg.le hTilde subset_union_right hSol hData hpos (fun p hp => (hPre' p hp).2.2.2.1)
    (fun p hp => (HG' p hp).2.2.1) hp (hxU.trans hU1) haSmall
    (by simpa only [hβeq, CL] using hlSmall)
  have he' : |e| ≤ C * |p.1| ^ (2 - alphaC c) := by simpa only [C, CL, hβeq] using he
  refine ⟨⟨e, he', hEq⟩, ?_⟩
  let Q := |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hda : dvRA c Λ p ≤ Cd * (1 + Q) := by
    have hd : dvRA c Λ p = 1 / 2 + k * Q := by dsimp [dvRA, k, Q]; ring
    rw [hd]
    dsimp [Cd]
    nlinarith [mul_nonneg hk.le hQ]
  have hI := HI |p.1| hx (hxU.trans hUI')
  calc
    |partialV D r p - dvRA c Λ p| = dvRA c Λ p * |e| := by
      rw [hEq, show dvRA c Λ p * (1 + e) - dvRA c Λ p = dvRA c Λ p * e by ring,
        abs_mul, abs_of_pos Phias301.dvRA_pos]
    _ ≤ (Cd * (1 + Q)) * (C * |p.1| ^ (2 - alphaC c)) :=
      mul_le_mul hda he' (abs_nonneg _) (by positivity)
    _ = (1 + Q) * ((C * Cd) * |p.1| ^ β) := by rw [hβeq]; ring
    _ ≤ (1 + Q) * ((1 / 2) * |p.1| ^ (β / 2)) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by rw [hβeq]; ring

end CriticalCollapse.NonColl
