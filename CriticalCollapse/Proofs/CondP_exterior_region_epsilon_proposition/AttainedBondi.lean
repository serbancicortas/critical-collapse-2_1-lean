module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.P66ExtB.RadialChart
public import CriticalCollapse.Proofs.RiiEps.FirstStripPhysicalBondiFields
public import CriticalCollapse.Proofs.CovRootA.Jets
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- Restrict iterated Bondi derivatives when the lower-order differentiated
fields have one derivative on the larger domain. This includes the incoming
scalar derivative, whose outgoing iterates use the wave equation. -/
theorem exteriorBondi_radialRestrict {E D : Set (ℝ × ℝ)} {r rE f fE : ℝ × ℝ → ℝ}
    {m : ℕ} (hSub : E ⊆ D) (hE : UniqueDiffOn ℝ E)
    (hr : DifferentiableOn ℝ r D) (er : EqOn rE r E) (ef : EqOn fE f E)
    (hReg : ∀ i < m, DifferentiableOn ℝ ((BdBondi.radial D r)^[i] f) D) :
    ∀ i ≤ m, EqOn ((BdBondi.radial E rE)^[i] fE) ((BdBondi.radial D r)^[i] f) E := by
  intro i hi
  induction i with
  | zero => exact ef
  | succ i ih =>
    have hi' : i < m := by omega
    intro p hp
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change partialV E ((BdBondi.radial E rE)^[i] fE) p / partialV E rE p =
      partialV D ((BdBondi.radial D r)^[i] f) p / partialV D r p
    rw [partialV_congr (ih hi'.le) hp,partialV_congr er hp,
      Model2.partialV_subset hSub hE hp (hReg i hi' p (hSub hp)),
      Model2.partialV_subset hSub hE hp (hr p (hSub hp))]

/-- Full solution regularity supplies differentiability of the first three
fields in a Bondi iteration. -/
theorem exteriorBondi_regularity {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 4 r D)
    (hPos : ∀ p ∈ D, 0 < partialV D r p) (hf : ContDiffOn ℝ 3 f D) :
    ∀ i < 3, DifferentiableOn ℝ ((BdBondi.radial D r)^[i] f) D := by
  have hr₃ : ContDiffOn ℝ 3 r D := hr.of_le (by norm_num)
  have hv : ∀ p ∈ D, partialV D r p ≠ 0 := fun p hp => (hPos p hp).ne'
  have h₁ : ContDiffOn ℝ 2 (BdBondi.radial D r f) D :=
    RiiEps.radial_operator_contDiffOn hD hr₃ hf hv
  have h₂ : ContDiffOn ℝ 1 (BdBondi.radial D r (BdBondi.radial D r f)) D :=
    RiiEps.radial_operator_contDiffOn hD (hr₃.of_le (by norm_num)) h₁ hv
  intro i hi
  interval_cases i
  · exact hf.differentiableOn (by norm_num)
  · exact h₁.differentiableOn (by norm_num)
  · exact h₂.differentiableOn (by norm_num)

/-- The wave equation supplies one outgoing derivative of regularity
for the derivatives of the incoming scalar field on the full rectangle. -/
theorem exteriorBondi_incomingRegularity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hInt : D ⊆ closure (interior D)) (hPos : ∀ p ∈ D, 0 < partialV D r p)
    (hrPos : ∀ p ∈ D, 0 < r p) :
    ∀ i < 3, DifferentiableOn ℝ ((BdBondi.radial D r)^[i] (partialU D φ)) D := by
  have hD := hs.2.1
  have hr := hs.2.2.2.1
  have hφ := hs.2.2.2.2.1
  have hφu : ContDiffOn ℝ 2 (partialU D φ) D := DoubleNull.contDiffOn_partialU hφ hD
  have hrv : ContDiffOn ℝ 3 (partialV D r) D := DoubleNull.contDiffOn_partialV hr hD
  have hφuv := (CovRootA.mixedJetRegularity hs (fun p hp => (hrPos p hp).ne')).1
  have hφvu : ContDiffOn ℝ 2 (partialV D (partialU D φ)) D := by
    apply hφuv.congr
    intro p hp
    exact (DoubleNull.partialU_partialV_comm (hφ.of_le (by norm_num)) hD hp (hInt hp)).symm
  have h₁ : ContDiffOn ℝ 2 (BdBondi.radial D r (partialU D φ)) D :=
    hφvu.div (hrv.of_le (by norm_num)) (fun p hp => (hPos p hp).ne')
  have h₂ : ContDiffOn ℝ 1 (BdBondi.radial D r (BdBondi.radial D r (partialU D φ))) D :=
    RiiEps.radial_operator_contDiffOn hD (hr.of_le (by norm_num)) h₁
      (fun p hp => (hPos p hp).ne')
  intro i hi
  interval_cases i
  · exact hφu.differentiableOn (by norm_num)
  · exact h₁.differentiableOn (by norm_num)
  · exact h₂.differentiableOn (by norm_num)

/-- Derivatives of a scalar profile on a closed radius interval agree with
the iterated Bondi derivative on the parent domain. The derivative test uses
regularity of each lower-order iterate, including at the slice endpoints. -/
theorem exteriorBondi_profileJets {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u lo hi : ℝ} {m : ℕ} (hlo : lo < hi) (hr : ContDiffOn ℝ 4 r D)
    (hSlice : MapsTo (fun v => (u,v)) (Icc lo hi) D)
    (hrV : ∀ v ∈ Icc lo hi, 0 < partialV D r (u,v)) :
    let R := fun v => r (u,v)
    let J := Icc (R lo) (R hi)
    let P := fun ρ => f (u, Function.invFunOn R (Icc lo hi) ρ)
    ContDiffOn ℝ m P J →
    (∀ i < m, DifferentiableOn ℝ ((BdBondi.radial D r)^[i] f) D) →
    ∀ i ≤ m, ∀ v ∈ Icc lo hi,
      iteratedDerivWithin i P J (R v) = ((BdBondi.radial D r)^[i] f) (u,v) := by
  intro R J P hP hReg
  let I := Icc lo hi
  have hI := uniqueDiffOn_Icc hlo
  have hRd (v : ℝ) (hv : v ∈ I) : HasDerivWithinAt R (partialV D r (u,v)) I v :=
    GammaCe.trace_hasDerivWithinAt hSlice (hr.differentiableOn (by norm_num) _ (hSlice hv))
  obtain ⟨hJlt,hImage,_,hLeft,_,_⟩ := P66ExtB.radialChart_interval (r := R) hlo
    (hr.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice)
    (fun v hv => by rw [(hRd v hv).derivWithin (hI v hv)]; exact hrV v hv)
  have hRJ : MapsTo R I J := by
    intro v hv
    change R v ∈ Icc (R lo) (R hi)
    rw [← hImage]
    exact mem_image_of_mem R hv
  have hJ := uniqueDiffOn_Icc hJlt
  intro i hi
  induction i with
  | zero =>
    intro v hv
    change f (u,Function.invFunOn R I (R v)) = f (u,v)
    rw [hLeft hv]
  | succ i ih =>
    have hi' : i < m := by omega
    intro v hv
    let g := (BdBondi.radial D r)^[i] f
    let G := iteratedDerivWithin i P J
    have hgi : DifferentiableWithinAt ℝ g D (u,v) := hReg i hi' _ (hSlice hv)
    have hGi : DifferentiableWithinAt ℝ G J (R v) := by
      apply hP.differentiableOn_iteratedDerivWithin _ hJ _ (hRJ hv)
      exact_mod_cast hi'
    have hw := GammaCe.trace_hasDerivWithinAt hSlice hgi
    have hComp := hGi.hasDerivWithinAt.comp v (hRd v hv) hRJ
    have hEq := (hI v hv).eq_deriv _ hw
      (hComp.congr (fun z hz => (ih (by omega) z hz).symm) (ih (by omega) v hv).symm)
    rw [iteratedDerivWithin_succ,Function.iterate_succ_apply']
    change derivWithin G J (R v) = partialV D g (u,v) / partialV D r (u,v)
    exact (eq_div_iff (hrV v hv).ne').mpr hEq.symm

/-- The finite exterior Bondi profile is also the radial profile of the
frozen full rectangle on its positive-label part. -/
theorem exteriorBondi_restrictedProfileJets {D E : Set (ℝ × ℝ)}
    {r rE f fE : ℝ × ℝ → ℝ} {u lo hi : ℝ} {m : ℕ}
    (hlo : lo < hi) (hr : ContDiffOn ℝ 4 r D)
    (hSub : E ⊆ D) (hE : UniqueDiffOn ℝ E)
    (hSlice : MapsTo (fun v => (u,v)) (Icc lo hi) E)
    (hrV : ∀ v ∈ Icc lo hi, 0 < partialV D r (u,v))
    (er : EqOn rE r E) (ef : EqOn fE f E)
    (hReg : ∀ i < m, DifferentiableOn ℝ ((BdBondi.radial D r)^[i] f) D) :
    let R := fun v => rE (u,v)
    let J := Icc (R lo) (R hi)
    let P := fun ρ => fE (u, Function.invFunOn R (Icc lo hi) ρ)
    ContDiffOn ℝ m P J →
    ∀ i ≤ m, ∀ v ∈ Icc lo hi,
      iteratedDerivWithin i P J (R v) = ((BdBondi.radial D r)^[i] f) (u,v) := by
  intro R J P hP
  have hrd := hr.differentiableOn (by norm_num)
  have hEq := exteriorBondi_radialRestrict hSub hE hrd er ef hReg
  have hRreg : ContDiffOn ℝ 4 rE E := (hr.mono hSub).congr er
  have hRv (v : ℝ) (hv : v ∈ Icc lo hi) : 0 < partialV E rE (u,v) := by
    rw [partialV_congr er (hSlice hv),
      Model2.partialV_subset hSub hE (hSlice hv) (hrd _ (hSub (hSlice hv)))]
    exact hrV v hv
  have hFreg (i : ℕ) (hi : i < m) :
      DifferentiableOn ℝ ((BdBondi.radial E rE)^[i] fE) E :=
    ((hReg i hi).mono hSub).congr (hEq i hi.le)
  intro i hi v hv
  have h := exteriorBondi_profileJets hlo hRreg hSlice hRv hP hFreg i hi v hv
  exact h.trans (hEq i hi (hSlice hv))

/-- Convert the finite prescribed radius-profile bounds to the frozen
Bondi operators, including the mixed third-order scalar row. -/
theorem exteriorAttained_bondiRows {Λ a b W C : ℝ} {PT : Set (ℝ × ℝ)}
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hW : 0 < W)
    (hs : IsDoubleNullSolution 3 Λ PT Ω r φ)
    (hInt : PT ⊆ closure (interior PT))
    (hPos : ∀ p ∈ PT, 0 < r p ∧ 0 < partialV PT r p) :
    let E := Icc a b ×ˢ Icc 0 W
    E ⊆ PT → EqOn ΩE Ω E → EqOn rE r E → EqOn φE φ E →
    (let I := Icc (0 : ℝ) W
    ∀ u ∈ Icc a b,
      let R := fun v => rE (u,v)
      let J := Icc (R 0) (R W)
      let V := Function.invFunOn R I
      let γ := fun ρ => Gt36.bondiGamma E ΩE rE (u,V ρ)
      let g := fun ρ => Gt36.bondiGammabar E rE (u,V ρ)
      let Φ := fun ρ => φE (u,V ρ)
      let N := fun ρ => partialU E φE (u,V ρ)
      ContDiffOn ℝ 3 γ J ∧ ContDiffOn ℝ 3 g J ∧
      ContDiffOn ℝ 3 Φ J ∧ ContDiffOn ℝ 3 N J ∧
      ∀ v ∈ I,
        C⁻¹/|u|^2 ≤ γ (R v) ∧ γ (R v) ≤ C/|u|^2 ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j γ J (R v)| ≤ C/|u|^(j+2)) ∧
        |g (R v)| ≤ C ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j g J (R v)| ≤ C/|u|^j) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j Φ J (R v)| ≤ C/|u|^j) ∧
        |N (R v)| ≤ C/|u| ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j N J (R v)| ≤ C/|u|^(j+1))) →
    (∀ p ∈ E,
            let γ := lapseGamma PT Ω r
            let γBar := lapseGammaBar PT r
            C⁻¹ * |p.1| ^ (-2 : ℝ) ≤ γ p ∧ γ p ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr1 PT r γ p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr2 PT r γ p| ≤ C * |p.1| ^ (-4 : ℝ) ∧
            |bondiDr3 PT r γ p| ≤ C * |p.1| ^ (-5 : ℝ) ∧
            |γBar p| ≤ C ∧
            |bondiDr1 PT r γBar p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT r γBar p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT r γBar p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr1 PT r φ p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT r φ p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT r φ p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |partialU PT φ p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr1 PT r (partialU PT φ) p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr2 PT r (partialU PT φ) p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr3 PT r (partialU PT φ) p| ≤ C * |p.1| ^ (-4 : ℝ)) := by
  intro E hSub eΩ er eφ hBounds
  have hE : UniqueDiffOn ℝ E := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)
  have hr := hs.2.2.2.1
  have hφ := hs.2.2.2.2.1
  have hr' := hr.differentiableOn (by norm_num)
  have hφ' := hφ.differentiableOn (by norm_num)
  have hSlope (p : ℝ × ℝ) (hp : p ∈ PT) := (hPos p hp).2
  let γ := lapseGamma PT Ω r
  let g := lapseGammaBar PT r
  have eγ : EqOn (Gt36.bondiGamma E ΩE rE) γ E := by
    intro p hp
    change ΩE p / partialV E rE p = Ω p / partialV PT r p
    rw [eΩ hp,partialV_congr er hp,Model2.partialV_subset hSub hE hp (hr' p (hSub hp))]
  have eg : EqOn (Gt36.bondiGammabar E rE) g E := by
    intro p hp
    change -2 * partialU E rE p = -2 * partialU PT r p
    rw [partialU_congr er hp,Model2.partialU_subset hSub hE hp (hr' p (hSub hp))]
  have eN : EqOn (partialU E φE) (partialU PT φ) E := by
    intro p hp
    rw [partialU_congr eφ hp,Model2.partialU_subset hSub hE hp (hφ' p (hSub hp))]
  have hΓ : ContDiffOn ℝ 3 γ PT :=
    hs.2.2.1.div (DoubleNull.contDiffOn_partialV hr hs.2.1) (fun p hp => (hSlope p hp).ne')
  have hBar : ContDiffOn ℝ 3 g PT :=
    contDiffOn_const.mul (DoubleNull.contDiffOn_partialU hr hs.2.1)
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  have hu0 : u < 0 := hu.2.trans_lt hb
  have hAbs : 0 ≤ |u| := abs_nonneg _
  have powNeg (j : ℕ) : (|u|^j)⁻¹ = |u|^(-(j : ℝ)) := by
    rw [Real.rpow_neg hAbs,Real.rpow_natCast]
  have hSlice : MapsTo (fun z => (u,z)) (Icc 0 W) E := fun z hz => ⟨hu,hz⟩
  have hRv (z : ℝ) (hz : z ∈ Icc 0 W) : 0 < partialV PT r (u,z) :=
    hSlope _ (hSub (hSlice hz))
  obtain ⟨hPγ,hPg,hPφ,hPN,hAt⟩ := hBounds u hu
  have jetγ := exteriorBondi_restrictedProfileJets hW hr hSub hE hSlice hRv er eγ
    (exteriorBondi_regularity hs.2.1 hr hSlope hΓ) hPγ
  have jetg := exteriorBondi_restrictedProfileJets hW hr hSub hE hSlice hRv er eg
    (exteriorBondi_regularity hs.2.1 hr hSlope hBar) hPg
  have jetφ := exteriorBondi_restrictedProfileJets hW hr hSub hE hSlice hRv er eφ
    (exteriorBondi_regularity hs.2.1 hr hSlope hφ) hPφ
  have jetN := exteriorBondi_restrictedProfileJets hW hr hSub hE hSlice hRv er eN
    (exteriorBondi_incomingRegularity hs hInt hSlope (fun p hp => (hPos p hp).1)) hPN
  obtain ⟨hγlo,hγhi,hγj,hglo,hgj,hφj,hNlo,hNj⟩ := hAt v hv
  have hγ0 := jetγ 0 (by decide) v hv
  have hg0 := jetg 0 (by decide) v hv
  have hN0 := jetN 0 (by decide) v hv
  simp only [iteratedDerivWithin_zero,Function.iterate_zero_apply] at hγ0 hg0 hN0
  dsimp only at hγlo hγhi hglo hNlo
  rw [hγ0] at hγlo hγhi
  rw [hg0] at hglo
  rw [hN0] at hNlo
  have bound {j L : ℕ} {x : ℝ} (h : |x| ≤ C / |u|^(j+L)) :
      |x| ≤ C * |u|^(-(j : ℝ) - L) := by
    rw [div_eq_mul_inv,powNeg] at h
    simpa only [Nat.cast_add, neg_add_rev, sub_eq_add_neg, add_comm] using h
  have hj (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 3) : j ≤ 3 := hj.2
  have γrow (j : ℕ) (h : j ∈ Icc (1 : ℕ) 3) :
      |((BdBondi.radial PT r)^[j] γ) (u,v)| ≤ C * |u|^(-(j : ℝ) - 2) := by
    rw [← jetγ j (hj j h) v hv]
    exact bound (hγj j h)
  have grow (j : ℕ) (h : j ∈ Icc (1 : ℕ) 3) :
      |((BdBondi.radial PT r)^[j] g) (u,v)| ≤ C * |u|^(-(j : ℝ)) := by
    rw [← jetg j (hj j h) v hv]
    simpa only [div_eq_mul_inv,powNeg] using hgj j h
  have φrow (j : ℕ) (h : j ∈ Icc (1 : ℕ) 3) :
      |((BdBondi.radial PT r)^[j] φ) (u,v)| ≤ C * |u|^(-(j : ℝ)) := by
    rw [← jetφ j (hj j h) v hv]
    simpa only [div_eq_mul_inv,powNeg] using hφj j h
  have Nrow (j : ℕ) (h : j ∈ Icc (1 : ℕ) 3) :
      |((BdBondi.radial PT r)^[j] (partialU PT φ)) (u,v)| ≤ C * |u|^(-(j : ℝ) - 1) := by
    rw [← jetN j (hj j h) v hv]
    simpa only [Nat.cast_one] using bound (hNj j h)
  have D1 (f : ℝ × ℝ → ℝ) : (BdBondi.radial PT r)^[1] f = bondiDr1 PT r f := by
    rw [Function.iterate_one]
    rfl
  have D2 (f : ℝ × ℝ → ℝ) : (BdBondi.radial PT r)^[2] f = bondiDr2 PT r f := by
    rw [Function.iterate_succ_apply', D1]
    rfl
  have D3 (f : ℝ × ℝ → ℝ) : (BdBondi.radial PT r)^[3] f = bondiDr3 PT r f := by
    rw [Function.iterate_succ_apply', D2]
    rfl
  refine ⟨?_,?_,?_,?_,?_,hglo,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [div_eq_mul_inv,powNeg,Nat.cast_ofNat] using hγlo
  · simpa only [div_eq_mul_inv,powNeg,Nat.cast_ofNat] using hγhi
  · simpa only [D1,D2,D3,γ,g,Nat.cast_one,show -(1:ℝ)-2 = -3 by norm_num] using γrow 1 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_ofNat,show -(2:ℝ)-2 = -4 by norm_num] using γrow 2 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_ofNat,show -(3:ℝ)-2 = -5 by norm_num] using γrow 3 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_one] using grow 1 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_ofNat] using grow 2 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_ofNat] using grow 3 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_one] using φrow 1 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_ofNat] using φrow 2 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_ofNat] using φrow 3 (by decide)
  · rw [Real.rpow_neg hAbs,Real.rpow_one]
    simpa only [div_eq_mul_inv] using hNlo
  · simpa only [D1,D2,D3,γ,g,Nat.cast_one,show -(1:ℝ)-1 = -2 by norm_num] using Nrow 1 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_ofNat,show -(2:ℝ)-1 = -3 by norm_num] using Nrow 2 (by decide)
  · simpa only [D1,D2,D3,γ,g,Nat.cast_ofNat,show -(3:ℝ)-1 = -4 by norm_num] using Nrow 3 (by decide)

end CriticalCollapse.Cond
