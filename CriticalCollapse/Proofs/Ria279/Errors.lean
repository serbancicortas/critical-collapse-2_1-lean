module

public import CriticalCollapse.Proofs.Ri211.SourceForcing

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact GarfR LocRi191 Ri211

/-- Paper L1091,L1099–1102: incoming absolute background interaction density. -/
noncomputable def incomingII (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ) (c : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  |partialU D f p| *
    (|partialU D (phi c) p * (partialV D (fun q => Real.log (r q)) p -
      partialV D (fun q => Real.log (radius q)) p)| +
    |partialV D (phi c) p * (partialU D (fun q => Real.log (r q)) p -
      partialU D (fun q => Real.log (radius q)) p)|)

/-- Paper L1091,L1103–1104: first outgoing absolute interaction density. -/
noncomputable def outgoingII1 (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ) (c : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  |partialV D f p * partialU D (phi c) p *
    (partialV D (fun q => Real.log (r q)) p -
      partialV D (fun q => Real.log (radius q)) p)|

/-- Paper L1091,L1105: second outgoing absolute interaction density. -/
noncomputable def outgoingII2 (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ) (c : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  |partialV D f p * partialV D (phi c) p *
    (partialU D (fun q => Real.log (r q)) p -
      partialU D (fun q => Real.log (radius q)) p)|

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1150,L1099–1105; RI-GAPS-A L192–193): the three individual
nonnegative interaction integrands extend continuously to the centre.
Uses the landed RIA-IE radius factorization. -/
theorem improveA1_split_continuous {D : Set (ℝ × ℝ)} {u v : ℝ} (c : ℝ)
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ D0) {r f : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hz : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2) ∧ partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0)
    (hpos : ∀ p ∈ centreTriangle u v, p.1 < p.2 → 0 < r p) :
    ContinuousOn (incomingII D r f c) (centreTriangle u v) ∧
      ContinuousOn (outgoingII1 D r f c) (centreTriangle u v) ∧
      ContinuousOn (outgoingII2 D r f c) (centreTriangle u v) := by
  let T := centreTriangle u v
  let A := partialU D f
  let B := partialV D f
  have hA := (contDiffOn_partialU (n := 1) hf hD).continuousOn.mono hsub
  have hB := (contDiffOn_partialV (n := 1) hf hD).continuousOn.mono hsub
  obtain ⟨R,hR,hReq,hRc⟩ := riaIe_factor_first hD (hr.of_le (by norm_num)) hsub
    (fun t ht => (hz t ht).1)
  have hRp : ∀ p ∈ T, 0 < R p := by
    intro p hp
    by_cases he : p.1 = p.2
    · have hpt : p = (p.1,p.1) := Prod.ext rfl he.symm
      rw [hpt,hRc p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩,
        (hz p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩).2.1]
      norm_num
    · have hrp := hpos p hp (lt_of_le_of_ne hp.2.1 he)
      rw [hReq p hp] at hrp
      exact (mul_pos_iff.mp hrp).resolve_right
        (by intro h; linarith [h.1, hp.2.1]) |>.2
  have hRinv : ContinuousOn (fun p => (R p)⁻¹) T :=
    hR.continuousOn.inv₀ (fun p hp => (hRp p hp).ne')
  obtain ⟨P,hP,hPeq,-⟩ := riaIe_factor_first hD
    ((contDiffOn_partialV (n := 1) hr hD).sub contDiffOn_const) hsub
    (fun t ht => sub_eq_zero.mpr (hz t ht).2.1)
  obtain ⟨Q,hQ,hQeq,-⟩ := riaIe_factor_first (f := fun q => partialU D r q + 1/2) hD
    ((contDiffOn_partialU (n := 1) hr hD).add contDiffOn_const) hsub
    (fun t ht => by rw [(hz t ht).2.2.1]; ring)
  have hrG : ContDiffOn ℝ 2 radius D := by
    change ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (p.2-p.1)/2) D
    fun_prop
  have hru : ∀ p ∈ D, partialU D radius p = -(1/2) := by
    intro p hp
    simpa [Jet] using partialU_eq_of_hasFDerivWithinAt
      (garfExact_radius_jet p).hasFDerivWithinAt (hD p hp)
  have hrv : ∀ p ∈ D, partialV D radius p = 1/2 := by
    intro p hp
    simpa [Jet] using partialV_eq_of_hasFDerivWithinAt
      (garfExact_radius_jet p).hasFDerivWithinAt (hD p hp)
  obtain ⟨H,hH,hHeq⟩ := riaIe_factor_second hD (hr.sub hrG) hsub (by
    intro t ht
    have htd : (t,t) ∈ D := hsub ⟨ht.1,le_rfl,ht.2⟩
    constructor
    · simp only [(hz t ht).1, radius, sub_self, zero_div]
    · rw [partialV_sub (hD _ htd)
        (hr.differentiableOn (by norm_num) _ htd) (hrG.differentiableOn (by norm_num) _ htd),
        (hz t ht).2.1,hrv _ htd,sub_self])
  have hφG : ContDiffOn ℝ 2 (phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num)).mono hD0
  have hGU := (contDiffOn_partialU (n := 1) hφG hD).continuousOn.mono hsub
  have hGV := (contDiffOn_partialV (n := 1) hφG hD).continuousOn.mono hsub
  let LU := fun p => (Q p+H p)*(R p)⁻¹
  let LV := fun p => (P p-H p)*(R p)⁻¹
  have hLUc : ContinuousOn LU T := (hQ.add hH).continuousOn.mul hRinv
  have hLVc : ContinuousOn LV T := (hP.sub hH).continuousOn.mul hRinv
  have he : ∀ p ∈ T, p.1 ≠ p.2 →
      (partialU D (fun q => Real.log (r q)) p -
        partialU D (fun q => Real.log (radius q)) p = LU p) ∧
      (partialV D (fun q => Real.log (r q)) p -
        partialV D (fun q => Real.log (radius q)) p = LV p) := by
    intro p hp he
    have hg : p.2-p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hd := hsub hp
    have hrp := hpos p hp (lt_of_le_of_ne hp.2.1 he)
    have hrg : 0 < radius p := by
      change 0 < (p.2-p.1)/2
      have hh := lt_of_le_of_ne hp.2.1 he
      linarith
    have hrd := hr.differentiableOn (by norm_num) p hd
    have hrgd := hrG.differentiableOn (by norm_num) p hd
    have hlogU := GT03.partialU_log (hD p hd) hrd hrp.ne'
    have hlogV := GT03.partialV_log (hD p hd) hrd hrp.ne'
    have hlogGU := GT03.partialU_log (hD p hd) hrgd hrg.ne'
    have hlogGV := GT03.partialV_log (hD p hd) hrgd hrg.ne'
    rw [hru p hd] at hlogGU
    rw [hrv p hd] at hlogGV
    have hrad : r p - radius p = (p.2-p.1)^2*H p := hHeq p hp
    have hq : partialU D r p+1/2 = (p.2-p.1)*Q p := hQeq p hp
    have hv : partialV D r p-1/2 = (p.2-p.1)*P p := hPeq p hp
    have hRR : r p = (p.2-p.1)*R p := hReq p hp
    have hRN : R p ≠ 0 := (hRp p hp).ne'
    have hnorm : R p-1/2 = (p.2-p.1)*H p := by
      apply (mul_left_cancel₀ hg)
      dsimp only [radius] at hrad
      rw [hRR] at hrad
      nlinarith [hrad]
    have hLU : partialU D (fun q => Real.log (r q)) p -
        partialU D (fun q => Real.log (radius q)) p = (Q p+H p)*(R p)⁻¹ := by
      rw [hlogU,hlogGU]
      change (r p)⁻¹*partialU D r p - ((p.2-p.1)/2)⁻¹ * (-(1/2)) = _
      rw [hRR]
      field_simp [hg,hRN]
      nlinarith [hnorm,hq]
    have hLV : partialV D (fun q => Real.log (r q)) p -
        partialV D (fun q => Real.log (radius q)) p = (P p-H p)*(R p)⁻¹ := by
      rw [hlogV,hlogGV]
      change (r p)⁻¹*partialV D r p - ((p.2-p.1)/2)⁻¹ * (1/2) = _
      rw [hRR]
      field_simp [hg,hRN]
      nlinarith [hnorm,hv]
    exact ⟨hLU,hLV⟩
  have hI : ContinuousOn (fun p => |A p| *(|partialU D (phi c) p*LV p|+
      |partialV D (phi c) p*LU p|)) T :=
    hA.abs.mul ((hGU.mul hLVc).abs.add (hGV.mul hLUc).abs)
  have hO1 : ContinuousOn (fun p => |B p*partialU D (phi c) p*LV p|) T :=
    ((hB.mul hGU).mul hLVc).abs
  have hO2 : ContinuousOn (fun p => |B p*partialV D (phi c) p*LU p|) T :=
    ((hB.mul hGV).mul hLUc).abs
  have hzero : ∀ p ∈ T, p.1 = p.2 → A p = 0 ∧ B p = 0 := by
    intro p hp he
    have hpt : p = (p.1,p.1) := Prod.ext rfl he.symm
    have hc := hz p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩
    exact ⟨(congrArg A hpt).trans hc.2.2.2.1,(congrArg B hpt).trans hc.2.2.2.2⟩
  refine ⟨hI.congr ?_,hO1.congr ?_,hO2.congr ?_⟩
  all_goals
    intro p hp
    by_cases hp0 : p.1 = p.2
    · obtain ⟨ha,hb⟩ := hzero p hp hp0
      simp only [incomingII,outgoingII1,outgoingII2,A,B] at ha hb ⊢
      simp only [ha,hb,abs_zero,zero_mul]
    · obtain ⟨hu,hv⟩ := he p hp hp0
      simp only [incomingII,outgoingII1,outgoingII2,A,B,hu,hv]

end CriticalCollapse.Ria279
