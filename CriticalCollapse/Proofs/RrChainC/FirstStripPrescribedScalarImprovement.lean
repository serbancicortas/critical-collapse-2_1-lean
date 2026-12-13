module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedApproximateGradient
public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedBoundaryEnergy
public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteCoveredResidual
public import CriticalCollapse.Proofs.Prio12.FirstStripCoveredEnergyCoefficients
public import CriticalCollapse.Proofs.Prio12.FirstStripPastEnergyFromWave
public import CriticalCollapse.Proofs.EpsChainB.FirstStripCoveredEnergy

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Geom NCData DoubleNull Elem B0 B0x287 Rrx294 EpsChainB Prio12

/-- RR-64-B1, RR64B-CLOSE §§3.2–3.4. On each covered first-strip test
past, the prescribed clipped traces supply both boundary energies and
both source residual terms in the frozen wave energy improvement. -/
theorem rr64b1_prescribedScalarImprovement {n : ℕ} {Λ Cr Cu Cd : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd) :
    ∃ U > 0, ∃ e > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let α := alphaC d
      let β := 2-α
      let K := (curveCoeffEps c Λ eps)^b
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      let δ₁ := RiiEps.energyOne m
      let δ₂ := RiiEps.energyTwo m
      let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
      let I := regionIEps uIn t c Λ eps
      let _E := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ VC t}
      ∀ {P D G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      let B := S ∩ D
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let T := F '' B
      let L := F '' (S ∩ G)
      let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
      let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
        partialV D φ (uCurve d Λ v,v)/partialV D r (uCurve d Λ v,v)
      let φC := fun u => φ (u,vCurve d Λ u)
      let Φ := phiA d Λ θ φC ∘ w
      let ψ := fun q => φ (w q)-Φ q
      let f := partialU T ψ
      let g := partialV T ψ
      let Q := fun p : ℝ × ℝ =>
        {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      uIn < t → S ⊆ P → G ⊆ D → IsBPast P D → IsBPast P G →
      (∃ O, IsOpen O ∧ D = O ∩ P) → IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ q ∈ B, 0 < r q) →
      UniqueDiffOn ℝ I → I ⊆ D → HasCenterData I (phiCenterLog d) Ω r φ →
      (∀ v, (t,v) ∈ I →
        r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
      (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ B) →
      (∀ p ∈ S ∩ G, |p.1|/4 ≤ r p ∧ |r p-|p.1|/2| ≤ Cr*|p.1|^(a+2) ∧
        |partialU D r p+1/2| ≤ Cu*|p.1|^2 ∧
        (∃ e : ℝ, |e| ≤ Cd*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e))) →
      (∀ p ∈ L,
        (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
          (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^δ₁ ∧
        (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ |p.1|^δ₂) →
      ∀ p ∈ L,
        (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
          (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ (1/2)*|p.1|^δ₁ ∧
        (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ (1/2)*|p.1|^δ₂ := by
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 ≤ (n:ℝ) := by positivity
  have hc := b0c_sq_eq n hn
  have hc' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨UB,hUB,EB,hEB,CB,hCB,HB⟩ := rr64b1_prescribedBoundaryEnergy hn hΛ
  obtain ⟨UT,hUT,ET,hET,L₀,hL₀,HT⟩ := rr64b1_prescribedTraces hn hΛ
  obtain ⟨UA,hUA,EA,hEA,M,hM,HA⟩ := rr64b1_prescribedApproximateGradient hn hΛ
  obtain ⟨UM,hUM,EM,hEM,A,hA,HM⟩ := rr64b1_prescribedSweepRows hn hΛ
  obtain ⟨UR,hUR,ER,hER,CR,hCR,HR⟩ :=
    RrChainD.rr64b1_finiteCoveredResidual n (b0c n) Λ 3 L₀ hnR hc' hΛ (by norm_num) hL₀.le
  obtain ⟨EW,hEW,_,HW⟩ := firstStrip_perturbedIndexWindow n hnR
  let C₁ := 4*Cu+4*Cr
  let C₂ := (4*Cd+8*Cr)*((n:ℝ)*(1+|Λ|))
  let C := CB+CR+M+C₁+C₂+(n:ℝ)*|Λ|+2*(n:ℝ)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCB' : CB ≤ C := by dsimp only [C]; linarith [hCB,hCR,mul_nonneg hn₀ (abs_nonneg Λ)]
  have hCR' : CR ≤ C := by dsimp only [C]; linarith [hCB,hCR,mul_nonneg hn₀ (abs_nonneg Λ)]
  have hM' : M ≤ C := by dsimp only [C]; linarith [hCB,hCR,mul_nonneg hn₀ (abs_nonneg Λ)]
  have hC₁' : C₁ ≤ C := by dsimp only [C]; linarith [hCB,hCR,mul_nonneg hn₀ (abs_nonneg Λ)]
  have hC₂' : C₂ ≤ C := by dsimp only [C]; linarith [hCB,hCR,mul_nonneg hn₀ (abs_nonneg Λ)]
  have hΛC : (n:ℝ)*|Λ| ≤ C := by dsimp only [C]; linarith [hCB,hCR]
  have hNC : 2*(n:ℝ) ≤ C := by dsimp only [C]; linarith [hCB,hCR,mul_nonneg hn₀ (abs_nonneg Λ)]
  obtain ⟨US,hUS,HS⟩ := rr64b1_pastEnergyFromWave n (max 1 (|Λ|^2)) C hnR (le_max_left _ _) hC
  let U := min (min (min UB UT) (min UA UM)) (min (min UR 1) US)
  let e := min (min (min EB ET) (min EA EM)) (min ER EW)
  refine ⟨U,by dsimp [U]; positivity,e,by dsimp [e]; positivity,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he c t d a b m α β K VC uC δ₁ δ₂ S I E P D G Ω r φ
    B F T L w θ φC Φ ψ f g Q hIn hSP hGD hPast hPastG hOpen hSol₃ hRad hI hID hCI hTrace
    hMatching hGeo hWeak p hp
  have hSub (s : ℝ) (hs : U ≤ s) : uIn ∈ Ico (-s) 0 :=
    ⟨(neg_le_neg hs).trans hu.1,hu.2⟩
  have heCut (s : ℝ) (hs : e ≤ s) : eps ∈ Ioo (0:ℝ) (min s (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hs le_rfl)⟩
  have heOpen (s : ℝ) (hs : e ≤ s) : eps ∈ Ioo (0:ℝ) s :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans hs)⟩
  have hUB' : U ≤ UB := by dsimp [U]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUT' : U ≤ UT := by dsimp [U]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hUA' : U ≤ UA := by dsimp [U]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUM' : U ≤ UM := by dsimp [U]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hUR' : U ≤ UR := by dsimp [U]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hU1 : U ≤ 1 := by dsimp [U]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hUS' : U ≤ US := by dsimp [U]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hEB' : e ≤ EB := by dsimp [e]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hET' : e ≤ ET := by dsimp [e]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hEA' : e ≤ EA := by dsimp [e]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hEM' : e ≤ EM := by dsimp [e]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hER' : e ≤ ER := by dsimp [e]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hEW' : e ≤ EW := by dsimp [e]; exact (min_le_right _ _).trans (min_le_right _ _)
  have heW : eps ∈ Icc (0:ℝ) EW := ⟨he.1.le,(heOpen EW hEW').2.le⟩
  have hSol := LocRi191.gtContU_solution_two hSol₃
  obtain ⟨ha,ha₁,hml,hmn,haEq⟩ := HW c hc' eps heW
  have hm : 2 ≤ m := by
    change (n:ℝ)-0.02 ≤ m at hml
    linarith only [hnR,hml]
  have ht := uEps_neg he.1
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hb : 0 < b := sub_pos.mpr ha₁
  have hβ : 0 < β := (Riid288.curveC_exponents ha ha₁).2.1
  have hInv : b⁻¹ = 2*m := by change b⁻¹ = 2*(1/(2*b)); field_simp
  obtain ⟨hK,hKK⟩ := firstStripPower_coefficient_uniform hΛ ha ha₁
  have hE : F '' S = E := firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  have hTE : T ⊆ E := hE ▸ image_mono inter_subset_left
  have hLT : L ⊆ T := image_mono (inter_subset_inter_right _ hGD)
  have hPastT : ∀ q ∈ T, Q q ⊆ T := firstStrip_powerPastStable hΛ he.1 ha ha₁ hPast hSP
  have hPastL : ∀ q ∈ L, Q q ⊆ L := firstStrip_powerPastStable hΛ he.1 ha ha₁ hPastG hSP
  have hQT := (hPastL p hp).trans hLT
  have hCurve := HM uIn (hSub UM hUM') V0 hV0 Ωb rb φb hSb hCb eps (heCut EM hEM')
    hI hID hSol₃ hCI hTrace
  have hCurveD (u) (hu : u ∈ Icc uIn t) :
      (u,vCurve d Λ u) ∈ D ∧ 0 < r (u,vCurve d Λ u) ∧ 0 < partialV D r (u,vCurve d Λ u) :=
    ⟨(hMatching u hu).2,hRad _ (hMatching u hu),(by norm_num : (0:ℝ) < 1/4).trans_le (hCurve u hu).2.1⟩
  obtain ⟨hUniqueE,hT,hCl,_,_⟩ :=
    firstStrip_coveredScalarRegularity hΛ he.1 hIn ha ha₁ hSol hOpen hSP hCurveD
  obtain ⟨hSolB,hSolT,hΦ,hψ,_⟩ :=
    firstStrip_coveredWave hΛ he.1 hIn ha ha₁ hSol hOpen hSP hCurveD hRad
  have hNeg (q : ℝ × ℝ) (hq : q ∈ B) : q.2 < 0 :=
    hq.1.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hd ht)
  have hwF (q : ℝ × ℝ) (hq : q ∈ B) : w (F q) = q := by
    simp only [w,F,negativePowerChart_inverse hb.ne' (hNeg q hq),Prod.eta]
  have hRadT (q : ℝ × ℝ) (hq : q ∈ T) : 0 < (r ∘ w) q := by
    obtain ⟨z,hz,rfl⟩ := hq
    simpa only [Function.comp_apply,hwF z hz] using hRad z hz
  obtain ⟨hθR,hφR,hθB,hφB⟩ :=
    HT uIn (hSub UT hUT') V0 hV0 Ωb rb φb hSb hCb eps (heCut ET hET')
      hIn hI hID hSol₃ hCI hTrace
  obtain ⟨hFull,_⟩ := HA uIn (hSub UA hUA') V0 hV0 Ωb rb φb hSb hCb eps (heCut EA hEA')
    hIn hI hID hSol₃ hCI hTrace (F '' S) (subset_refl _) hUniqueE
  obtain ⟨_,hGrad⟩ := HA uIn (hSub UA hUA') V0 hV0 Ωb rb φb hSb hCb eps (heCut EA hEA')
    hIn hI hID hSol₃ hCI hTrace T (image_mono inter_subset_left) hT
  have hrd := hSol.2.2.2.1.differentiableOn (by norm_num)
  have hSize {q : ℝ × ℝ} (hq : q ∈ E) : |q.1| ≤ U := by
    rw [abs_of_neg (hq.2.1.trans_lt ht)]
    exact neg_le.mp (hu.1.trans hq.1)
  have hCoeff := rr64b1_coveredEnergyCoefficients (Λ := Λ) (n := n) ha₁ hCr hCu hCd
    (inter_subset_right : B ⊆ D) (inter_subset_inter_right S hGD) hSolB.2.1 hrd hNeg hm hmn
    (fun q hq => ⟨hq.1.1.2.1.trans_lt ht,
      (hSize (hTE (hLT (mem_image_of_mem F hq)))).trans hU1,
      hGeo q hq⟩)
  obtain ⟨hBoot₁,hBoot₂⟩ := rr64b1_weakEnergyInputs ht hK hβ (hLT.trans hTE) hPastL hWeak p hp
  rw [Measure.volume_eq_prod] at hBoot₁
  obtain ⟨hRes₁,hRes₂⟩ :=
    HR eps (heOpen ER hER') uIn (hSub UR hUR') φ θ φC (image_mono inter_subset_left) hT
      hθR hφR hθB hφB hIn hFull hψ p (hLT hp) δ₁ δ₂ hQT hBoot₁ hBoot₂
  obtain ⟨hFlux₁,hFlux₂⟩ :=
    HB uIn (hSub UB hUB') V0 hV0 Ωb rb φb hSb hCb eps (heCut EB hEB')
      hIn hI hID hSol₃ hCI hTrace B inter_subset_left inter_subset_right hSolB.2.1 hMatching p (hLT hp)
  have hpE := hTE (hLT hp)
  have hAlpha : RiiEps.alphaParameter m = α := by
    change RiiEps.squareParameter m*(RiiEps.squareParameter m+1) = a*(a+1)
    rw [haEq]
  have hAbs := HS (d := d) (Λ := Λ) (m := m) (K := K) (uIn := uIn) (t := t)
    hml hmn hK hKK ht haEq hΛC ((mul_le_mul_of_nonneg_left hmn (by norm_num)).trans hNC)
    (T := T) (L := L) (Ω := fun q => Ω (w q)/(b*(-(w q).2)^(b-1)))
    (r := r ∘ w) (φ := φ ∘ w) (Φ := Φ)
  have hSquare : RiiEps.squareParameter m = a := haEq
  simp only [hAlpha,hSquare] at hAbs
  refine hAbs hTE hCl hPastT hLT hPastL hSolT hRadT hΦ hWeak p hp
    ((hSize hpE).trans hUS') ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hU,hV⟩ := hGrad q (hLT (hPastL p hp hq))
    obtain ⟨_,hR,hS⟩ := hCoeff q (hPastL p hp hq)
    have hV' : |partialV T Φ q| ≤ M*(|q.1|^(-(1/2:ℝ))*|q.2|^(m-1)) := by
      rw [← mul_assoc]
      exact hV
    refine ⟨hU.trans (mul_le_mul_of_nonneg_right hM' (by positivity)),
      hV'.trans (mul_le_mul_of_nonneg_right hM'
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))),
      hR.trans (mul_le_mul_of_nonneg_right hC₁' (Real.rpow_nonneg (abs_nonneg _) _)),?_⟩
    let w' := fun z : ℝ × ℝ => (z.1,negativePowerChart (2*m) z.2)
    have hw' : w' = w := by
      dsimp only [w',w]
      rw [hInv]
    change |partialV T (r ∘ w) q/(r ∘ w) q-
        (2*(2*m*|q.2|^(2*m-1))*dvRA d Λ (w' q)/|q.1|)| ≤
      C*(|q.1|^(1-α)*(|q.2|^(2*m-1)+|q.1|^(a+2)))
    rw [hw']
    refine hS.trans ?_
    change C₂*|q.1|^(1-α)*(|q.2|^(2*m-1)+|q.1|^(a+2)) ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hC₂' (by positivity)
  · exact hRes₁.trans (mul_le_mul_of_nonneg_right hCR' (by positivity))
  · exact hRes₂.trans (mul_le_mul_of_nonneg_right hCR' (by positivity))
  · exact hFlux₁.trans (mul_le_mul_of_nonneg_right hCB' (by positivity))
  · exact hFlux₂.trans (mul_le_mul_of_nonneg_right hCB' (by positivity))

end CriticalCollapse.RrChainC
