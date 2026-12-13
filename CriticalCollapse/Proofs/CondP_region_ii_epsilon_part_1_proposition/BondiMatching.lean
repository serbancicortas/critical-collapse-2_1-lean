module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.MatchingData
public import CriticalCollapse.Proofs.RrChainB.FConstructed
public import CriticalCollapse.Proofs.BdBondi.Identities
import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
import CriticalCollapse.Proofs.GT03.ConstraintPropagation
import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem RiEps NCData MiscBGB RrChainA RrChainB DoubleNull LocRi191 Ri211 BdBondi

/-- Compare two radial derivatives on the source Bondi image with derivatives
on an ambient physical domain, using the actual radius and field traces. -/
private theorem radial_image_ambient {I D : Set (ℝ × ℝ)} {R r F f : ℝ × ℝ → ℝ}
    (hi : I ⊆ D) (hI : UniqueDiffOn ℝ I) (hD : UniqueDiffOn ℝ D)
    (hR : DifferentiableOn ℝ R I) (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hrv : ∀ p ∈ D, 0 < partialV D r p) (hEq : EqOn R r I) :
    let chart := Gt36.bondiMap R
    let B := chart '' I
    ContDiffOn ℝ 2 F B → EqOn (F ∘ chart) f I →
    ∀ j ≤ 2, ∀ p ∈ I, ((partialV B)^[j] F) (chart p) = ((radial D r)^[j] f) p := by
  intro chart B hF hG
  have hrvEq : EqOn (partialV I R) (partialV D r) I := fun p hp =>
    (Calc.partialV_congr hEq hp).trans (Model2.partialV_subset hi hI hp
      (hr.differentiableOn (by norm_num) p (hi hp)))
  have hv (p : ℝ × ℝ) (hp : p ∈ I) : partialV I R p ≠ 0 := (hrvEq hp).symm ▸ (hrv p (hi hp)).ne'
  have hB := RiEps.bondiImage_uniqueDiffOn hI hR hv
  have step {G g : ℝ × ℝ → ℝ} (hdG : DifferentiableOn ℝ G B) (hdg : DifferentiableOn ℝ g D)
      (heq : EqOn (G ∘ chart) g I) : EqOn (partialV B G ∘ chart) (radial D r g) I := by
    intro p hp
    have H := (Gt36.gt36_conversion_identities hI hp (hR p hp)
      (hdG _ (mem_image_of_mem _ hp)) (hv p hp)).1
    have he := (Calc.partialV_congr heq hp).trans (Model2.partialV_subset hi hI hp (hdg p (hi hp)))
    exact H.trans (congrArg₂ (· / ·) he (hrvEq hp))
  have h1 := step (hF.differentiableOn (by norm_num)) (hf.differentiableOn (by norm_num)) hG
  have hRad : ContDiffOn ℝ 1 (radial D r f) D :=
    (Calc.contDiffOn_partialV hD hf).div (Calc.contDiffOn_partialV hD hr) (fun p hp => (hrv p hp).ne')
  have h2 := step ((Calc.contDiffOn_partialV (n := 1) hB hF).differentiableOn one_ne_zero)
    (hRad.differentiableOn one_ne_zero) h1
  intro j hj p hp
  interval_cases j
  · exact hG hp
  · exact h1 hp
  · exact h2 hp

/-- On a source Region I Bondi image, the lapse, incoming radius slope,
scalar, and incoming scalar derivative give the four ambient families read
by the first-strip matching estimates. -/
private theorem firstStrip_bondiSourceReadings {I D : Set (ℝ × ℝ)} {Λ : ℝ}
    {O R F Ω r φ : ℝ × ℝ → ℝ}
    (hi : I ⊆ D) (hI : IsDoubleNullSolution 3 Λ I O R F)
    (hD : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hO : EqOn O Ω I) (hR : EqOn R r I) (hF : EqOn F φ I) :
    let chart := Gt36.bondiMap R
    let B := chart '' I
    let inv := Function.invFunOn chart I
    InjOn chart I → ContDiffOn ℝ 3 inv B →
    let Dr := radial D r
    let g := Gt36.bondiGamma I O R ∘ inv
    let gb := Gt36.bondiGammabar I R ∘ inv
    let ph := F ∘ inv
    let N := fun q => BondiConv2.bondiN B (gb q) ph q
    ∀ p ∈ I,
      (∀ j ≤ 2, ((partialV B)^[j] g) (chart p) = (Dr^[j]) (Gt36.bondiGamma D Ω r) p ∧
        ((partialV B)^[j] gb) (chart p) = (Dr^[j]) (Gt36.bondiGammabar D r) p ∧
        ((partialV B)^[j] ph) (chart p) = (Dr^[j]) φ p) ∧
      N (chart p) = partialU D φ p ∧ partialV B N (chart p) = Dr (partialU D φ) p := by
  intro chart B inv hinj hInv Dr g gb ph N
  have ueq {k K : ℝ × ℝ → ℝ} (h : EqOn k K I) (hK : DifferentiableOn ℝ K D) :
      EqOn (partialU I k) (partialU D K) I := fun p hp =>
    (Calc.partialU_congr h hp).trans (Model2.partialU_subset hi hI.2.1 hp (hK p (hi hp)))
  have veq {k K : ℝ × ℝ → ℝ} (h : EqOn k K I) (hK : DifferentiableOn ℝ K D) :
      EqOn (partialV I k) (partialV D K) I := fun p hp =>
    (Calc.partialV_congr h hp).trans (Model2.partialV_subset hi hI.2.1 hp (hK p (hi hp)))
  have hr := hD.2.2.2.1.differentiableOn (by norm_num)
  have hRI := hI.2.2.2.1.differentiableOn (by norm_num)
  have hvEq := veq hR hr
  have hvI (p : ℝ × ℝ) (hp : p ∈ I) : 0 < partialV I R p := (hvEq hp).symm ▸ hv p (hi hp)
  have gammaReg {T : Set (ℝ × ℝ)} {o s ψ : ℝ × ℝ → ℝ}
      (H : IsDoubleNullSolution 3 Λ T o s ψ) (v : ∀ p ∈ T, 0 < partialV T s p) :
      ContDiffOn ℝ 2 (Gt36.bondiGamma T o s) T := (H.2.2.1.of_le (by norm_num)).div
        (Calc.contDiffOn_partialV (n := 2) H.2.1 (H.2.2.2.1.of_le (by norm_num))) (fun p hp => (v p hp).ne')
  have barReg {T : Set (ℝ × ℝ)} {o s ψ : ℝ × ℝ → ℝ} (H : IsDoubleNullSolution 3 Λ T o s ψ) :
      ContDiffOn ℝ 2 (Gt36.bondiGammabar T s) T := contDiffOn_const.mul
        (Calc.contDiffOn_partialU (n := 2) H.2.1 (H.2.2.2.1.of_le (by norm_num)))
  have pull {k K : ℝ × ℝ → ℝ} (h : EqOn k K I) (hk : ContDiffOn ℝ 2 k I)
      (hK : ContDiffOn ℝ 2 K D) := radial_image_ambient (F := k ∘ inv) hi hI.2.1 hD.2.1 hRI
    (hD.2.2.2.1.of_le (by norm_num)) hK hv hR
    (hk.comp (hInv.of_le (by norm_num)) (surjOn_image chart I).mapsTo_invFunOn)
    (fun p hp => (congrArg k (hinj.leftInvOn_invFunOn hp)).trans (h hp))
  have hg := pull (k := Gt36.bondiGamma I O R) (K := Gt36.bondiGamma D Ω r)
    (fun _ hp => congrArg₂ (· / ·) (hO hp) (hvEq hp)) (gammaReg hI hvI) (gammaReg hD hv)
  have hgb := pull (k := Gt36.bondiGammabar I R) (K := Gt36.bondiGammabar D r)
    (fun _ hp => congrArg (fun z : ℝ => -2*z) (ueq hR hr hp)) (barReg hI) (barReg hD)
  have hph := pull hF (hI.2.2.2.2.1.of_le (by norm_num)) (hD.2.2.2.2.1.of_le (by norm_num))
  intro p hp
  refine ⟨fun j hj => ⟨hg j hj p hp,hgb j hj p hp,hph j hj p hp⟩,?_,?_⟩
  · have hcomp : EqOn (ph ∘ chart) F I := fun x hx => congrArg F (hinj.leftInvOn_invFunOn hx)
    have hreg : ContDiffOn ℝ 3 ph B := hI.2.2.2.2.1.comp hInv (surjOn_image chart I).mapsTo_invFunOn
    change BondiConv2.bondiN B (Gt36.bondiGammabar I R (inv (chart p))) ph (chart p) = _
    rw [show inv (chart p) = p from hinj.leftInvOn_invFunOn hp]
    exact (BondiConv2.bondiNConversion hI.2.1 hp (hRI p hp)
      (hreg.differentiableOn (by norm_num) _ (mem_image_of_mem chart hp))).trans
      ((Calc.partialU_congr hcomp hp).trans (ueq hF (hD.2.2.2.2.1.differentiableOn (by norm_num)) hp))
  · have hU := ueq hF (hD.2.2.2.2.1.differentiableOn (by norm_num))
    have hUV := veq hU ((Calc.contDiffOn_partialU (n := 1) hD.2.1
      (hD.2.2.2.2.1.of_le (by norm_num))).differentiableOn one_ne_zero)
    exact (rr63Dc2Cons_nullPullback hI.2.1 (hI.2.2.2.1.of_le (by norm_num))
      (hI.2.2.2.2.1.of_le (by norm_num)) hvI hinj (hInv.of_le (by norm_num)) hp).trans
      (congrArg₂ (· / ·) (hUV hp) (hvEq hp))

/-- RR-63-F on the prescribed physical development. All paired jets are
taken in the two ambient double-null domains. Its equal-radius conclusion
also gives physical background partners through the incoming matching point. -/
theorem firstStrip_prescribedRegionIBondi {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0:ℝ) 1) :
    let c := b0c n
    let θ := η/(40*(n:ℝ))
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ a ∈ Ico (-U) 0, ∃ M > 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ (b0D a) Ω r φ →
      HasCenterData (b0D a) (phiCenterLog c) Ω r φ →
      ∀ ε ∈ Ioo (0:ℝ) (min e (eps1 a)),
        let t := uEps ε
        let I := regionIEps a t c Λ ε
        ∀ D Ωe re φe, I ⊆ D → IsDoubleNullSolution 3 Λ D Ωe re φe →
        HasCenterData D (phiCenterLog (cEps c ε)) Ωe re φe →
        (∀ v, (t,v) ∈ I → re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
        (∀ p ∈ D, 0 < partialV D re p) →
        let Db := b0D a
        let Dr := radial Db r
        let Drε := radial D re
        let γ := Gt36.bondiGamma Db Ω r
        let γε := Gt36.bondiGamma D Ωe re
        let γbar := Gt36.bondiGammabar Db r
        let γbarε := Gt36.bondiGammabar D re
        let N := partialU Db φ
        let Nε := partialU D φe
        (∀ p ∈ I,
          let x := |p.1|
          let v := |p.2|
          let X := |p.1 / p.2|
          let loss := 4*θ
          (∀ i : ℕ, i ≤ 2 →
            |(Drε^[i]) γε p - (Dr^[i]) γ p| ≤ C*ε*v^(-(i:ℝ))*X^(c^2+loss)) ∧
          |γbarε p - γbar p| ≤ C*ε*r p*x^(1-loss) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
            |(Drε^[j]) γbarε p - (Dr^[j]) γbar p| ≤ C*ε*r p^(2-j)*X^(c^2+(j:ℝ)-1+loss) ∧
            |(Drε^[j]) φe p - (1-ε)*(Dr^[j]) φ p| ≤
              C*ε*r p*v^(1-(j:ℝ))*X^(c^2+(1/2:ℝ)+loss)) ∧
          |Nε p - (1-ε)*N p| ≤ C*ε*x^(1+alphaC c/(2*c^2)-alphaC c-loss) ∧
          |Drε Nε p - (1-ε)*Dr N p| ≤ C*ε*X^(c^2+(1/2:ℝ)+loss)) ∧
        ∀ v, (a,v) ∈ I → ∃ v', (a,v') ∈ Db ∧ re (a,v) = r (a,v') ∧
          ∀ i : ℕ, i ≤ 2 → |(Drε^[i]) φe (a,v) - (Dr^[i]) φ (a,v')| ≤ M*ε := by
  intro c θ
  obtain ⟨C,hC,UF,hUF,eF,heF,HF⟩ := rr63F_constructedSourceContract hn hΛ hη
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UF (min UG (bgSourceCutoff hn hΛ))
  let eΛ := 1/(16*(1+|Real.log |Λ| / Real.log 4|))
  let e := min eF (min (1/16) eΛ)
  refine ⟨C,hC,U,lt_min hUF (lt_min hUG.1 (bgSourceCutoff_pos hn hΛ)),e,
    lt_min heF (lt_min (by norm_num) (by dsimp [eΛ]; positivity)),?_⟩
  intro a ha
  have cone {A : ℝ} (h : U ≤ A) : a ∈ Ico (-A) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  obtain ⟨M,hM,H⟩ := HF a (cone (min_le_left _ _))
  refine ⟨M,hM,?_⟩
  intro Ω r φ hDb hCB ε he t I D Ωe re φe hiD hs hCe htr hpos Db Dr Drε γ γε γbar γbarε N Nε
  have cut {z : ℝ} (h : e ≤ z) : ε ∈ Ioo (0:ℝ) (min z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have he16 := cut (z := 1/16) (by simp [e,min_le_iff])
  have hc := b0c_sq_eq n hn
  obtain ⟨ht,_,_⟩ := HG c hc a (cone (by simp [U,min_le_iff])) ε he16
  obtain ⟨Z,hZ,hZE,hZO,hZR,hZF,_,hCE,paired,equal⟩ := H c hc ε (cut (min_le_left _ _))
  change Z.domainEps = I at hZE
  obtain ⟨hlo,hhi⟩ := rrP_sourceParameterBounds hn hc
  have hiZ : I ⊆ Z.domain := by
    rw [hZ]
    apply rrP_enlargedRegionInclusion hΛ hlo hhi he.1 (he16.2.trans_le (min_le_left _ _)).le
    · have haG := cone (A := UG) (by simp [U,min_le_iff])
      linarith only [haG.1,hUG.2]
    · exact he.2.le.trans ((min_le_left _ _).trans (by simp [e,min_le_iff,eΛ]))
  have hzD : Z.domain ⊆ Db := by
    intro p hp
    rw [hZ] at hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos (div_pos (rrP_curveCoefficient_pos hΛ) (by norm_num))
        (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have bgEq := BnChainA.bnasm_regionI_background_agreement hn hΛ
    (cone (by simp [U,min_le_iff])) hDb hCB
  have hO : EqOn Z.OmegaSq Ω Z.domain := fun p hp => (hZO hp).trans (bgEq p (hzD hp)).1.symm
  have hR : EqOn Z.radius r Z.domain := fun p hp => (hZR hp).trans (bgEq p (hzD hp)).2.1.symm
  have hF : EqOn Z.phi φ Z.domain := by
    intro p hp
    rw [hZF hp]
    simpa only [show c / b0c n = 1 from div_self (b0Par_c_pos n hn).ne',one_mul] using
      (bgEq p (hzD hp)).2.2.symm
  have hZS := hZE ▸ Z.solutionEps
  have hIC := hasCenterData_restrict (gtContU_solution_two hs) hCe hiD hZS.2.1
  have hCone v (hv : v ∈ Icc t (vCurveEps c Λ ε t)) :
      re (t,v) = Z.radiusEps (t,v) ∧ φe (t,v) = Z.phiEps (t,v) := by
    have hp : (t,v) ∈ I := ⟨ht.le,le_rfl,hv⟩
    rw [Z.radius_data v hv,Z.scalar_data v hv,hR (hiZ hp),hF (hiZ hp)]
    exact htr v hp
  have hZpos (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) : 0 < partialV I Z.radiusEps (t,v) := by
    rw [← hZE,Z.dRadius_eq hv]
    exact Z.dRadius_pos v hv
  have hcZ : HasCenterData I (phiCenterLog (cEps c ε)) Z.OmegaEpsSq Z.radiusEps Z.phiEps := hZE ▸ hCE
  have hEq := r63b4_prescribedRegionI_eq hΛ (uEps_neg he.1) ht.le Z.hab
    (Model2.isDoubleNullSolution_mono hs hiD hZS.2.1) hZS hIC hcZ
    (fun v hv => (hCone v hv).1) (fun v hv => (hCone v hv).2) hZpos
  have hmono := b0Mono hΛ (hDb.2.2.2.1.of_le (by norm_num)) hDb.2.2.2.2.2.1
    (fun p hp => (hDb.2.2.2.2.2.2 p hp).2.1)
    (fun u hu => (hCB.1 (u,u) ⟨hu.1,le_rfl,hu.2⟩).2.mpr rfl)
    (fun u hu => (hCB.2 (u,u) ⟨hu.1,le_rfl,hu.2⟩ rfl).1)
  have hvDb (p : ℝ × ℝ) (hp : p ∈ Db) : 0 < partialV Db r p :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (hmono p hp).2.1
  have srcPos {J E : Set (ℝ × ℝ)} {R' r' : ℝ × ℝ → ℝ} (h : J ⊆ E)
      (hu : UniqueDiffOn ℝ J) (hr : DifferentiableOn ℝ r' E) (eq : EqOn R' r' J)
      (pos : ∀ p ∈ E, 0 < partialV E r' p) (p : ℝ × ℝ) (hp : p ∈ J) : 0 < partialV J R' p := by
    rw [Calc.partialV_congr eq hp,Model2.partialV_subset h hu hp (hr p (h hp))]
    exact pos p (h hp)
  have hRB := srcPos hzD Z.solution.2.1 (hDb.2.2.2.1.differentiableOn (by norm_num)) hR hvDb
  have hRE := srcPos hiD hZS.2.1 (hs.2.2.2.1.differentiableOn (by norm_num))
    (fun p hp => (hEq p hp).2.1.symm) hpos
  have hrB : ContDiffOn ℝ 3 Z.radius Z.domain := Z.solution.2.2.2.1.of_le (by norm_num)
  have hInvB := rr63Dc2Cons_backgroundInverseC3 (show 0 ≤ c^2+2 by positivity)
    (div_pos (rrP_curveCoefficient_pos hΛ) (by norm_num))
    (hZ ▸ Z.solution.2.1) (hZ ▸ hrB) (hZ ▸ hRB)
  rw [← hZ] at hInvB
  have hGeom := epsilonRegion_compact_slices a t c Λ ε
  have hrE : ContDiffOn ℝ 3 Z.radiusEps I := hZS.2.2.2.1.of_le (by norm_num)
  have hInvE := Gt36.gt36_compact_chart hZS.2.1 hGeom.1 hGeom.2
    hrE hRE
  have bg := firstStrip_bondiSourceReadings hzD Z.solution hDb hvDb hO hR hF hInvB.1 hInvB.2
  have pert := firstStrip_bondiSourceReadings hiD hZS hs hpos (fun p hp => (hEq p hp).1.symm)
    (fun p hp => (hEq p hp).2.1.symm) (fun p hp => (hEq p hp).2.2.symm)
    hInvE.1.injOn hInvE.2.2.2.2
  rw [hZE] at paired equal
  constructor
  · intro p hp x v X loss
    obtain ⟨hg,hb,hgb,hφ,hN,hDrN⟩ := paired p hp
    obtain ⟨bgj,bgn,bgdn⟩ := bg p (hiZ hp)
    obtain ⟨pej,pen,pedn⟩ := pert p hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hi
      simp only [← (pej i hi).1,← (bgj i hi).1,Dr,Drε,γ,γε]
      simpa only [Gt36.bondiGamma,Function.comp_def,v,X,loss,θ,mul_assoc] using hg i hi
    · have b0 := (bgj 0 (by decide)).2.1
      have e0 := (pej 0 (by decide)).2.1
      simp only [Function.iterate_zero,id_eq] at b0 e0
      rw [← hR (hiZ hp)]
      simp only [← b0,← e0,γbar,γbarε]
      simpa only [Gt36.bondiGammabar,Function.comp_def,x,loss,θ,mul_assoc] using hb
    · intro j hj hj2
      obtain ⟨eg,ef⟩ := pej j hj2 |>.2
      obtain ⟨bg',bf⟩ := bgj j hj2 |>.2
      rw [← hR (hiZ hp)]
      constructor
      · simp only [Dr,Drε,γbar,γbarε,← eg,← bg']
        simpa only [Gt36.bondiGammabar,Function.comp_def,X,loss,θ,mul_assoc] using hgb j hj hj2
      · simp only [Dr,Drε,← ef,← bf]
        simpa only [Function.comp_def,v,X,loss,θ,mul_assoc] using hφ j hj hj2
    · simp only [N,Nε,← pen,← bgn]
      simpa only [Gt36.bondiGammabar,Function.comp_def,x,loss,θ,alphaC,mul_assoc] using hN
    · simp only [Dr,Drε,N,Nε,← pedn,← bgdn]
      simpa only [Gt36.bondiGammabar,Function.comp_def,X,loss,θ,mul_assoc] using hDrN
  · intro v hv
    have H := equal (Z.radiusEps (a,v)) (mem_image_of_mem (Gt36.bondiMap Z.radiusEps) hv)
    obtain ⟨⟨⟨u,w⟩,hw,hpw⟩,jets⟩ := H
    have hu : u = a := congrArg Prod.fst hpw
    subst u
    have hrw : Z.radius (a,w) = Z.radiusEps (a,v) := congrArg Prod.snd hpw
    refine ⟨w,hzD hw,((hEq _ hv).2.1.trans hrw.symm).trans (hR hw),?_⟩
    intro i hi
    have q := jets i hi
    have b := (bg _ hw).1 i hi |>.2.2
    have e := (pert _ hv).1 i hi |>.2.2
    rw [show Gt36.bondiMap Z.radius (a,w) = (a,Z.radiusEps (a,v)) from hpw] at b
    simp only [Dr,Drε,← b,← e]
    simpa only [Gt36.bondiMap,Function.comp_def] using q

end CriticalCollapse.Cond
