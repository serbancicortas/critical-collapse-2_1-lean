module

public import CriticalCollapse.Proofs.CondRR_64_B2.ChartAgreement
public import CriticalCollapse.Proofs.CondRR_64_B2.PhysicalAgreement
public import CriticalCollapse.Proofs.CondRR_64_B2.SIDESInterface
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem EpsChainB FrontierSIDES GammaCe Geom LocRi191 NCData
  RrChainA RrChainB RrChainC Rrx294

/-- The quantitative C23 rows on either open side in the supplied chart. -/
noncomputable abbrev rr64B2_openSideRowsOn {c Λ eps : ℝ}
    (uIn later C : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (z : ℝ) : Prop :=
  let X := epsilonSeam c Λ eps
  let t := uEps eps
  let B := firstStrip c Λ uIn eps
  let d := cEps c eps
  let a := d^2
  let b := 1-a
  let m := firstStripIndex c eps
  let Q := firstStripPowerV c eps
  let H := conePowerAnomaly source m
  let χ := renormalizedV H (Q X)
  let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
  let F := fun p : ℝ × ℝ => (p.1,χ p.2)
  let J := Icc z (Q X)
  let inv := Function.invFunOn χ J
  let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ (inv p.2))
  let rHat := r ∘ w
  let φHat := φ ∘ w
  let LHat := fun p => Real.log (Ω (w p)/(b*(-(w p).2)^(b-1))*Real.exp (-H (inv p.2)))
  let K := (curveCoeffEps c Λ eps)^b
  let uC := fun V : ℝ => -(|V|/K)^(1/(2-alphaC d))
  ∀ right : Bool,
    let side := Prod.snd ⁻¹' (if right then Ioi t else Iio t)
    let S := B ∩ side
    let D := F '' (P '' S)
    ∀ q ∈ P '' (firstStrip c Λ later eps ∩ side),
      let p := F q
      let U := |q.1|
      let W := |p.2|
      let Y := |uC q.2|
      let dU := partialU D
      let dV := partialV D
      |dV (dV rHat) p| ≤ C*(U^(2*a+3)+U^(a+2)*W^(m-1)*Y^(-(1/2):ℝ)+W^(2*m-2)) ∧
      |Real.sqrt (rHat p)*dV (dV φHat) p| ≤ C*(W^(m-2)+U^(2*a+5/2)) ∧
      |dU (dV (dV φHat)) p| ≤ C*(U^(-(3/2):ℝ)*W^(m-2)+U^(2*a+1)) ∧
      |dU (dV LHat) p| ≤ C*(U^a+W^(m-1)*U^(-(3/2):ℝ)) ∧
      |dU (dU (dV rHat)) p| ≤ C*U^a ∧
      |dU (dV (dV rHat)) p| ≤ C*(U^(2*a+2)+U^(a+1)*W^(m-1)*Y^(-(1/2):ℝ)) ∧
      |dU (dV (dV LHat)) p| ≤ C*(U^(2*a+1)+U^(-(3/2):ℝ)*W^(m-2)) ∧
      |dV (dV LHat) p| ≤ C*(U^(2*a+2)+W^(m-2)*Y^(-(1/2):ℝ)) ∧
      |dV (dV (dV rHat)) p| ≤ C*(U^(3*a+4)+U^(a+2)*W^(m-2)*Y^(-(1/2):ℝ)+W^(2*m-3)) ∧
      |Real.sqrt (rHat p)*dV (dV (dV φHat)) p| ≤
        C*(U^(3*a+7/2)+W^(m-3)+W^(m-2)*Y^(-(1/2):ℝ)*U^(a+3/2)) ∧
      |dV (dV (dV LHat)) p| ≤ C*(U^(3*a+3)+W^(m-2)*Y^(-(1/2):ℝ)+W^(m-3)*U^(-(1/2):ℝ)) ∧
      |dV (dV (dV (dV rHat))) p| ≤ C*(U^(4*a+5)+U^(a+2)*W^(m-2)*Y^(-(1/2):ℝ)+W^(m-3))

noncomputable abbrev rr64B2_openSideRows {c Λ eps : ℝ}
    (uIn C : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (z : ℝ) : Prop :=
  rr64B2_openSideRowsOn uIn uIn C Ω r φ source z

/-- The C23 rows transferred to any supplied solution on the specified range. -/
noncomputable abbrev rr64B2_suppliedSideRowsOnRange (n : ℕ) (Λ U e C : ℝ) : Prop :=
  ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
  ∀ Ωb rb φb : ℝ × ℝ → ℝ,
  IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
  HasCenterData (b0D uIn) (phiCenterLog (b0c n))
    (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
  ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)), uIn ≤ uEps eps → eps ≤ 1/16 →
  let c := b0c n
  let t := uEps eps
  let X := epsilonSeam c Λ eps
  let G := regionIEps uIn t c Λ eps
  let B := firstStrip c Λ uIn eps
  ∀ Ω r φ : ℝ × ℝ → ℝ,
  IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
  HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
  (∀ v, (t,v) ∈ G →
    r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
  ∀ (source : NonCollapsingSolutionData t X eps Λ) (z : ℝ),
  z < firstStripPowerV c eps t →
  source.domainEps = G → EqOn Ω source.OmegaEpsSq G →
  EqOn r source.radiusEps G → EqOn φ source.phiEps G →
  let b := 1-(cEps c eps)^2
  let Q := firstStripPowerV c eps
  let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
  let J := Icc z (Q X)
  MapsTo Prod.snd (P '' B) J →
  rr64B2_openSideRows uIn C Ω r φ source z

/-- Transfer the SIDES rows to the supplied chart without changing the
parameter range or coefficient. -/
theorem rr64B2_transferSideRows {n : ℕ} {Λ U e C : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hSides : rr64b2SidesOnRange n Λ U e C) :
    rr64B2_suppliedSideRowsOnRange n Λ U e C := by
  intro uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps heps hIn hCap
    c t X G B Ω r φ hSol hCenter hTrace source z hz hSource hΩ hr hφ
    b Q P J hMap
  unfold rr64B2_openSideRows rr64B2_openSideRowsOn
  intro _ _ _ d a _ m _ H χ _ F _ inv w rHat φHat LHat K uC right _ S D q hq
  have hc := b0c_sq_eq n hn
  have ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ heps.1.le hCap
  have ha₀ : 3/4 ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hm : 0 < m := one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ha₁))
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd (uEps_neg heps.1)
  obtain ⟨_,_,_,_,_,_,dev,_,hPolygon,hB,hG,hCenter',hTrace',source',hSource',hΩ',hr',hφ',hRows⟩ :=
    hSides uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps heps hIn
  have hDom : dev.domain = kM uIn t X := dev.sub.antisymm hPolygon
  have hDev3 : IsDoubleNullSolution 3 Λ (kM uIn t X) dev.lapse dev.radius dev.scalar :=
    Eq.mp (congrArg (fun D => IsDoubleNullSolution 3 Λ D dev.lapse dev.radius dev.scalar) hDom)
      dev.solution
  have hBPoly : B ⊆ kM uIn t X := hB.trans dev.sub
  have hGPoly : G ⊆ kM uIn t X := hG.trans dev.sub
  have cone (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ G := hSource ▸ source.coneEps v hv
  have trace (v : ℝ) (hv : v ∈ Icc t X) :
      r (t,v) = dev.radius (t,v) ∧ φ (t,v) = dev.scalar (t,v) :=
    ⟨(hTrace v (cone v hv)).1.trans (hTrace' v (cone v hv)).1.symm,
      (hTrace v (cone v hv)).2.trans (hTrace' v (cone v hv)).2.symm⟩
  obtain ⟨eΩ,er,eφ⟩ := rr64B2_physicalAgreement hX source source' hGPoly hBPoly hΛ
    hSol (gtContU_solution_two hDev3) hCenter hCenter' hSource hSource' hΩ hr hφ hΩ' hr' hφ' trace
  have hCone : EqOn (fun v => source.radiusEps (t,v)) (fun v => source'.radiusEps (t,v)) (Icc t X) :=
    fun v hv => (hr (cone v hv)).symm.trans ((trace v hv).1.trans (hr' (cone v hv)))
  have hMono := negativePowerLabel_strictMono hm
  have ht := uEps_neg heps.1
  have hZ₂Lo : Q uIn ≤ Q t := hMono.monotoneOn hu.2 ht hIn
  have hRange (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 ∧ Q p.2 ∈ J ∧ Q p.2 ∈ Icc (Q uIn) (Q X) := by
    have hv : p.2 < 0 := hp.1.2.trans_lt hX
    have hPower : negativePowerChart b p.2 = Q p.2 := by
      change -(-p.2)^b = -|p.2|^(1/(2*m))
      have hExp : 1/(2*m) = b := firstStripPower_exponent ha₁
      rw [hExp,abs_of_neg hv]
    have hpJ : negativePowerChart b p.2 ∈ J := hMap (mem_image_of_mem P hp.1)
    have hpPoly := hBPoly hp.1
    exact ⟨hv,hPower ▸ hpJ, hMono.monotoneOn hu.2 hv (hpPoly.1.trans hpPoly.2.2.1),
      hMono.monotoneOn hv hX hp.1.2⟩
  have hSPoly : S ⊆ kM uIn t X := inter_subset_left.trans hBPoly
  obtain ⟨hZ,hD,hrHat,hφHat,hLHat⟩ := rr64B2_correctedSideAgreement ha₁ hX source source'
    hCone (eΩ.mono hSPoly) (er.mono hSPoly) (eφ.mono hSPoly) hz.le hZ₂Lo hRange
  obtain ⟨p,hp,rfl⟩ := hq
  have hCut : (if p.2 < t then Iio t else Ioi t) = (if right then Ioi t else Iio t) := by
    cases right
    · exact ite_eq_left (show p.2 < t from hp.2)
    · exact ite_eq_right (not_lt_of_gt (show t < p.2 from hp.2))
  have hNe : p.2 ≠ t := by
    cases right
    · exact (show p.2 < t from hp.2).ne
    · exact (show t < p.2 from hp.2).ne'
  have hWeight : uC (P p).2 = inverseEpsilonCurve c Λ eps p.2 :=
    rr64B2_matchingCurveWeight hΛ ha₀ ha₁ (hRange p hp).1
  have Hrows := hRows p hp.1 hNe
  dsimp only at Hrows
  rw [hCut] at Hrows
  let Z₂ := fun p : ℝ × ℝ => (p.1,renormalizedV (conePowerAnomaly source' m) (Q X) (Q p.2))
  have hPoint : F (P p) = Z₂ p := hZ hp
  have hSet : (F ∘ P) '' S = Z₂ '' S := hD
  have hD₁ : D = (F ∘ P) '' S := image_image _ _ _
  change EqOn rHat _ ((F ∘ P) '' S) at hrHat
  change EqOn φHat _ ((F ∘ P) '' S) at hφHat
  change EqOn LHat _ ((F ∘ P) '' S) at hLHat
  dsimp only
  rw [hD₁,hPoint,hSet,hWeight]
  rw [hSet] at hrHat hφHat hLHat
  have vCongr {T : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g T) :
      EqOn (partialV T f) (partialV T g) T := fun _ hq => partialV_congr h hq
  have uCongr {T : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g T) :
      EqOn (partialU T f) (partialU T g) T := fun _ hq => partialU_congr h hq
  have hx : Z₂ p ∈ Z₂ '' S := mem_image_of_mem _ hp
  rw [hrHat hx, vCongr (vCongr hrHat) hx, vCongr (vCongr hφHat) hx, uCongr (vCongr (vCongr hφHat)) hx,
    uCongr (vCongr hLHat) hx, uCongr (uCongr (vCongr hrHat)) hx, uCongr (vCongr (vCongr hrHat)) hx,
    uCongr (vCongr (vCongr hLHat)) hx, vCongr (vCongr hLHat) hx,
    vCongr (vCongr (vCongr hrHat)) hx, vCongr (vCongr (vCongr hφHat)) hx,
    vCongr (vCongr (vCongr hLHat)) hx, vCongr (vCongr (vCongr (vCongr hrHat))) hx]
  exact Hrows

/-- Transfer the landed SIDES estimate with its own cutoff witnesses. -/
theorem rr64B2_openSideBounds_on_SIDES_range {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, rr64B2_suppliedSideRowsOnRange n Λ U e C := by
  obtain ⟨C,hC,H⟩ := rr64b2Sides_source hn hΛ
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let η := (6*(n:ℝ)-1)/(160*(n:ℝ)^2)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨U,hU,e,he,hSides⟩ := H η ⟨hη,le_rfl⟩
  exact ⟨C,hC,U,hU,e,he,rr64B2_transferSideRows hn hΛ hSides⟩

end CriticalCollapse.Cond
