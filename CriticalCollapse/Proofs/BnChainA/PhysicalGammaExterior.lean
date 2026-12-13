module

public import CriticalCollapse.Proofs.BnChainA.PhysicalGammaTrace
public import CriticalCollapse.Proofs.CovRootA.PaperSolution
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.EpsChainA.GammaBackground

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 Elem DoubleNull

/-- BN-03 exterior gamma computation (TeX L.2358–2359). On the physical
background, the normalized centre data give the Region II limit and Ray-v
bounds the variation on the exterior. Both error coefficients are uniform
in the cone and outgoing label. -/
theorem bn03_physical_gamma_exterior
    (n : ℕ) (hn : 4 ≤ n) (Λ κ C : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ U > 0, ∃ CG > 0, ∀ uIn : ℝ, |uIn| ≤ U → uIn < 0 →
      ∀ V0 ∈ Ioc (0:ℝ) 1, ∀ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
          φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) r (u,b0VGamma n u) /
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
      (∀ p ∈ b0D uIn, (p.2-p.1)/2 ≤ r (toUV n p)) →
      (∀ p ∈ regionExt uIn V0,
        κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
        |r p| ≤ C * |p.1| ∧
        |partialV (regionExt uIn V0) φ p| ≤ C * |p.1| ^ (b0c n ^ 2 + 1)) →
      let γ := fun p => Ω p / partialV (b0P n uIn V0) r p
      ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0, ∃ e0 e1 : ℝ,
        γ (u,V) = γ (u,0) * (1+e0) ∧
        |e0| ≤ CG * V * |u| ^ (b0c n ^ 2 + 1) ∧
        γ (u,V) = (4*(b0c n ^ 2+2)/|Λ|) * |u| ^ (-2:ℝ) * (1+e1) ∧
        |e1| ≤ CG * |u| ^ (2-b0alpha n) := by
  obtain ⟨A,hA,UA,hUA,curve⟩ := RiiOwnerC.actualSource_curveData n hn Λ hΛ
  obtain ⟨UT,hUT,CT,hCT,trace⟩ :=
    bn03_physical_gamma_trace_of_curveData n hn Λ hΛ A hA
  have hc := b0Par_c_sq_mem n hn
  have hc' := hc.2 hc.1
  obtain ⟨CG,hCG,assemble⟩ := EpsChainA.gammaBackgroundExterior_of_logDerivative_and_limit
    (b0c n) Λ (4*C^3/κ) CT (by positivity) hCT.le hc'.1 hc'.2
  refine ⟨min UA (min UT 1), lt_min hUA (lt_min hUT zero_lt_one), CG, hCG, ?_⟩
  intro uIn hu huIn V0 hV0 Ω r φ hsol hrad hrows γ
  let D := b0P n uIn V0
  let E := regionExt uIn V0
  let F := b0D uIn
  let W := paperLapse n Ω
  let R := fun p => r (toUV n p)
  let Φ := fun p => φ (toUV n p)
  obtain ⟨hp,centre⟩ := CovRootA.covPaperCentre_fromSolution_of_inputs hn huIn hV0.1 hsol
  have hpaper := hp 2 le_rfl
  have hmaps : MapsTo (fun t : ℝ => (t,t)) (Ico uIn 0) F :=
    fun _ ht => ⟨ht.1,le_rfl,ht.2⟩
  have hm : ∀ t ∈ Ico uIn 0, hawkingMass Λ F W R (t,t) = 0 := by
    intro t ht
    have hz := (centre t ht).1
    have hd := J0c.hasDerivWithinAt_diagonal
      (hpaper.2.2.2.1.differentiableOn (by norm_num) (t,t) (hmaps ht)) hmaps
    have hd0 : HasDerivWithinAt (fun s => R (s,s)) 0 (Ico uIn 0) t :=
      (hasDerivWithinAt_const t (Ico uIn 0) 0).congr (fun s hs => (centre s hs).1) hz
    have hsum := (uniqueDiffOn_Ico uIn 0 t ht).eq_deriv _ hd hd0
    rw [(centre t ht).2.1] at hsum
    have hU : partialU F R (t,t) = -(1/2) := by linarith
    unfold hawkingMass
    rw [show W (t,t) = 1 from (centre t ht).2.2.1,
        show R (t,t) = 0 from hz, hU, show partialV F R (t,t) = 1/2 from (centre t ht).2.1]
    norm_num
  have hCenter : HasCenterData F (phiCenterLog (b0c n)) W R Φ :=
    Prio9.bn06_backgroundCentreData hpaper (fun t ht => (centre t ht).1)
      (fun t ht => (centre t ht).2.1) hm (fun t ht => (centre t ht).2.2.2) hrad
  have huA : uIn ∈ Ico (-UA) 0 := by
    have hh := hu.trans (min_le_left UA (min UT 1))
    rw [abs_of_neg huIn] at hh
    exact ⟨by linarith,huIn⟩
  have huT : uIn ∈ Ico (-UT) 0 := by
    have hh := hu.trans ((min_le_right UA (min UT 1)).trans (min_le_left UT 1))
    rw [abs_of_neg huIn] at hh
    exact ⟨by linarith,huIn⟩
  have hu1 : |uIn| ≤ 1 := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCurve := curve (b0c n) (b0c_sq_eq n hn) uIn huA W R Φ hpaper hCenter
  have hsub : E ⊆ D := fun p hp => ⟨hp.1,hp.2.1,
    (b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hE : E = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [E,regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc,and_assoc]
  have hEd : UniqueDiffOn ℝ E := by
    rw [hE]
    exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0.1)
  have hsE := Model2.isDoubleNullSolution_mono hsol.1 hsub hEd
  have hRv : ∀ p ∈ E, 0 < partialV E r p := fun p hp =>
    (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)).trans_le
      (hrows p hp).1
  have hEq : ∀ p ∈ E, γ p = Ω p / partialV E r p := by
    intro p hp
    change Ω p / partialV D r p = _
    rw [Model2.partialV_subset hsub hEd hp (hsol.1.2.2.2.1.differentiableOn
      (by norm_num) p (hsub hp))]
  let g := fun p => Ω p / partialV E r p
  have hG : ∀ p ∈ E, 0 < g p :=
    fun p hp => div_pos (hsE.2.2.2.2.2.1 p hp) (hRv p hp)
  have hb := trace uIn huT V0 hV0.1 Ω r φ hsol.1 hCenter hCurve
  have hg0 (u : ℝ) (hu : u ∈ Ico uIn 0) : 0 < partialV D r (u,0) := by
    have he : (u,0) ∈ E := ⟨hu.1,hu.2,le_rfl,hV0.1.le⟩
    rw [← Model2.partialV_subset hsub hEd he (hsol.1.2.2.2.1.differentiableOn
      (by norm_num) _ (hsub he))]
    exact hRv _ he
  have bound : ∀ p ∈ E, |partialV E (fun q => Real.log (g q)) p| ≤
      (4*C^3/κ) * |p.1|^(b0c n^2+1) := by
    intro p hp
    have hu0 : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    obtain ⟨hslope,hr,hφ⟩ := hrows p hp
    have he := Ident.pDvLogGamma_fst hsE hp (hRv p hp).ne'
    change |partialV E (fun q => Real.log (Model2.renormLapse E Ω r q)) p| ≤ _
    rw [he,abs_div,abs_mul,abs_pow,abs_of_pos (hRv p hp)]
    have hnum : |r p| * |partialV E φ p|^2 ≤ (C*|p.1|)*(C*|p.1|^(b0c n^2+1))^2 := by
      gcongr
    calc
      _ ≤ ((C*|p.1|)*(C*|p.1|^(b0c n^2+1))^2)/(κ/4*|p.1|^(b0c n^2+2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hslope
      _ = _ := by
        have hpow : |p.1|^(b0c n^2+2) = |p.1|^(b0c n^2+1)*|p.1| := by
          rw [show b0c n^2+2 = (b0c n^2+1)+1 by ring, Real.rpow_add hu0, Real.rpow_one]
        rw [hpow]
        field_simp [hκ.ne', (Real.rpow_pos_of_pos hu0 (b0c n^2+1)).ne', hu0.ne']
  change ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0, _
  apply assemble uIn hu1 V0 hV0 γ (partialV E (fun q => Real.log (g q)))
  · intro u hu V hV
    rw [hEq (u,V) ⟨hu.1,hu.2,hV.1,hV.2⟩]
    exact hG _ ⟨hu.1,hu.2,hV⟩
  · intro u hu V hV
    have hpt : (u,V) ∈ E := ⟨hu.1,hu.2,hV⟩
    have hO := hsE.2.2.1.differentiableOn (by norm_num) _ hpt
    have hR := DoubleNull.differentiableWithinAt_partialV
      (hsE.2.2.2.1.of_le (by norm_num)) hEd hpt
    have hdg : DifferentiableWithinAt ℝ g E (u,V) := by
      simpa only [g,div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply] using!
        hO.mul (hR.inv (hRv _ hpt).ne')
    have hd := B0.hasDerivWithinAt_vslice (hdg.log (hG _ hpt).ne')
      (fun W hW => show (u,W) ∈ E from ⟨hu.1,hu.2,hW⟩)
    exact hd.congr (fun W hW => congrArg Real.log (hEq _ ⟨hu.1,hu.2,hW⟩))
      (congrArg Real.log (hEq _ hpt))
  · exact fun u hu V hV => bound (u,V) ⟨hu.1,hu.2,hV⟩
  · intro u hu
    obtain ⟨hlim,e,he,hvalue⟩ := hb u hu (hg0 u hu)
    exact ⟨hlim,e,hvalue,by simpa only [b0alpha] using he⟩

end CriticalCollapse.BnChainA
