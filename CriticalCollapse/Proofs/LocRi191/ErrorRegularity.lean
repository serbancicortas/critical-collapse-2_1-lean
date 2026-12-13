module

public import CriticalCollapse.Proofs.LocRi191.Quotients

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set DoubleNull CentreExt GarfExact GarfR

/--, arXiv v1 L.1149: the source error I, with
f denoting the scalar difference /062's a=partialU f, b=partialV f. -/
noncomputable def riaErrorI (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  energyErrorI (r p) (partialU D f p) (partialV D f p)
    (partialU D r p+1/2) (partialV D r p-1/2)

/--, arXiv v1 L.1150: the source error II, with
f denoting the scalar difference from the Garfinkle triple of parameter c. -/
noncomputable def riaErrorII (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ) (c : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  energyErrorII (partialU D f p) (partialV D f p)
    (partialU D (fun q => Real.log (r q)) p - partialU D (fun q => Real.log (radius q)) p)
    (partialV D (fun q => Real.log (r q)) p - partialV D (fun q => Real.log (radius q)) p)
    (partialU D (phi c) p) (partialV D (phi c) p)

/-- Graph node RIA-IE: both source errors are
continuous on the closed triangle, after their apparent singularities are
removed using precisely the centre value/first-jet conclusions of RIA-JET.
This is stronger than the boundedness required for integration. -/
theorem riaIe_errors_continuous {D : Set (ℝ × ℝ)} {u v : ℝ} (c : ℝ)
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ D0) {r f : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hz : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2) ∧ partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0)
    (hpos : ∀ p ∈ centreTriangle u v, p.1 < p.2 → 0 < r p) :
    ContinuousOn (riaErrorI D r f) (centreTriangle u v) ∧
      ContinuousOn (riaErrorII D r f c) (centreTriangle u v) := by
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
  let I : ℝ × ℝ → ℝ := fun p => -(A p-B p)*(Q p*B p+P p*A p)*(R p)⁻¹
  let II : ℝ × ℝ → ℝ := fun p => -(A p-B p)*
    (((Q p+H p)*(R p)⁻¹)*partialV D (phi c) p +
      ((P p-H p)*(R p)⁻¹)*partialU D (phi c) p)
  have hI : ContinuousOn I T :=
    ((hA.sub hB).neg.mul ((hQ.continuousOn.mul hB).add (hP.continuousOn.mul hA))).mul hRinv
  have hII : ContinuousOn II T :=
    (hA.sub hB).neg.mul
      ((((hQ.add hH).continuousOn.mul hRinv).mul hGV).add
        (((hP.sub hH).continuousOn.mul hRinv).mul hGU))
  have heI : EqOn (riaErrorI D r f) I T := by
    intro p hp
    by_cases he : p.1 = p.2
    · have hpt : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hc := hz p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩
      have ha : A p = 0 := (congrArg A hpt).trans hc.2.2.2.1
      have hb : B p = 0 := (congrArg B hpt).trans hc.2.2.2.2
      change energyErrorI (r p) (A p) (B p) _ _ = I p
      simp only [energyErrorI,I,ha,hb,sub_self,neg_zero,zero_mul,zero_div]
    · have hg : p.2-p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
      change energyErrorI (r p) (A p) (B p) (partialU D r p+1/2)
        (partialV D r p-1/2) = _
      rw [hReq p hp,hQeq p hp,hPeq p hp]
      dsimp only [energyErrorI,I]
      field_simp [hg, (hRp p hp).ne']
  have heII : EqOn (riaErrorII D r f c) II T := by
    intro p hp
    by_cases he : p.1 = p.2
    · have hpt : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hc := hz p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩
      have ha : A p = 0 := (congrArg A hpt).trans hc.2.2.2.1
      have hb : B p = 0 := (congrArg B hpt).trans hc.2.2.2.2
      change -(A p-B p)*_ = -(A p-B p)*_
      simp only [ha,hb,sub_self,neg_zero,zero_mul]
    · have hg : p.2-p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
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
      simp only [riaErrorII,energyErrorII,II,A,B,hLU,hLV]
  exact ⟨hI.congr heI,hII.congr heII⟩

end CriticalCollapse.LocRi191
