module

public import CriticalCollapse.Proofs.NonColl.SeamPrescribedC23Assembly
public import CriticalCollapse.Proofs.NonColl.SeamFirstStripRegionITransfer
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter B0 B0x287 DoubleNull Elem FrontierSeam GammaCe Geom LocRi191 MiscBGB Model2
  NCData EpsChainB Ri211 RrChainA Rrx294 RrChainB RrChainC
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
The full first-strip existence and Region I matching conclusions
identify the moving curve data on one prescribed development.
The 11 C23 bounds have a single coefficient over the first-strip
range, before any cone or perturbation is fixed. They control the
commuted physical representations and give the classical seam band. -/
theorem seamC3S1_prescribedBand_of_inputs
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A)
    (hRR64B1 : type_of% (rr64B1_constructedSourceContract hn hΛ A hA.le))
    (hSEAMC3RI :
    ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n:ℝ)^2) ∧
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c Λ eps
      ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ ∧
      HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ ∧
      (∀ v, (a,v) ∈ G →
        r (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      let left := G ∩ {p : ℝ × ℝ | p.2 ≤ a}
      let right := G ∩ {p : ℝ × ℝ | a ≤ p.2}
      let L := fun p => Real.log (Ω p)
      let ray := {u : ℝ | (u,a) ∈ G ∧ u < a}
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] φ) (u,a) = ((partialV right)^[k] φ) (u,a) ∧
        ((partialV left)^[k] L) (u,a) = ((partialV right)^[k] L) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] r) (u,a) = ((partialV right)^[k] r) (u,a)) ∧
      (∀ i j, i+j ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialU left)^[i] ((partialV left)^[j] r)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] r)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] φ)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] φ)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] L)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] L)) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u ∈ ray,
        HasDerivWithinAt (fun t => Real.sqrt (r (t,a)) *
          (((partialV right)^[k] φ) (t,a) - ((partialV left)^[k] φ) (t,a))) 0 ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[k] L) (t,a) -
          ((partialV left)^[k] L) (t,a)) 0 ray u) ∧
      (∀ u ∈ ray, ∃ dφ dL : ℝ,
        HasDerivWithinAt (fun t => ((partialV left)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV left)^[3] L) (t,a)) dL ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] L) (t,a)) dL ray u) ∧
      ContDiffOn ℝ 3 r G ∧ ContDiffOn ℝ 3 φ G ∧ ContDiffOn ℝ 3 L G ∧
      ContinuousOn ((partialV G)^[4] r) G)
    (hRR64B2SIDES :
    let U := hRR64B1.choose
    let e := hRR64B1.choose_spec.2.choose
    ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let c := b0c n
    let t := uEps eps
    let G := regionIEps uIn t c Λ eps
    let B := firstStrip c Λ uIn eps
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
    HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
    (∀ v, (t,v) ∈ G →
      r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
    ∀ (source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ) (z : ℝ),
    z < firstStripPowerV c eps t →
    source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
    source.domainEps = G → EqOn Ω source.OmegaEpsSq G →
    EqOn r source.radiusEps G → EqOn φ source.phiEps G →
    let b := 1-(cEps c eps)^2
    let m := 1/(2*b)
    let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
    let H := fun W => if firstStripPowerV c eps t < W then H₀ (outgoingPowerInverse m W)
      else H₀ (outgoingPowerInverse m (firstStripPowerV c eps t))
    let χ := renormalizedV H Vend
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let F := fun q : ℝ × ℝ => (q.1,χ q.2)
    let inv := Function.invFunOn χ J
    let back := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ (inv q.2))
    let R := r ∘ back
    let Φ := φ ∘ back
    let O := fun q => Ω (back q)/(b*(-(back q).2)^(b-1))*Real.exp (-H (inv q.2))
    let d := cEps c eps
    let K := (curveCoeffEps c Λ eps)^b
    let β := 2-alphaC d
    let curveU := fun W : ℝ => -(|inv W| /K)^(1/β)
    let left := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Iio t)
    let right := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Ioi t)
    let Lhat := fun q => Real.log (O q)
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd (P '' B) J →
    ∀ D ∈ ({left,right} : Set (Set (ℝ × ℝ))), ∀ q ∈ D,
      let Dᵤ := partialU D
      let V := partialV D
      let U := |q.1|
      let W := |q.2|
      let Uc := |curveU q.2|
      |V (V R) q| ≤ C*(U^(2*d^2+3) + U^(d^2+2)*W^(m-1)*Uc^(-(1/2):ℝ) + W^(2*m-2)) ∧
      |Real.sqrt (R q) * V (V Φ) q| ≤ C*(W^(m-2) + U^(2*d^2+5/2)) ∧
      |Dᵤ (V (V Φ)) q| ≤ C*(U^(-(3/2):ℝ)*W^(m-2) + U^(2*d^2+1)) ∧
      |Dᵤ (V Lhat) q| ≤ C*(U^(d^2) + W^(m-1)*U^(-(3/2):ℝ)) ∧
      |Dᵤ (Dᵤ (V R)) q| ≤ C*(U^(d^2)) ∧
      |Dᵤ (V (V R)) q| ≤ C*(U^(2*d^2+2) + U^(d^2+1)*W^(m-1)*Uc^(-(1/2):ℝ)) ∧
      |Dᵤ (V (V Lhat)) q| ≤ C*(U^(2*d^2+1) + U^(-(3/2):ℝ)*W^(m-2)) ∧
      |V (V Lhat) q| ≤ C*(U^(2*d^2+2) + W^(m-2)*Uc^(-(1/2):ℝ)) ∧
      |V (V (V R)) q| ≤ C*(U^(3*d^2+4) + U^(d^2+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(2*m-3)) ∧
      |Real.sqrt (R q) * V (V (V Φ)) q| ≤ C*(U^(3*d^2+7/2) + W^(m-3) + W^(m-2)*Uc^(-(1/2):ℝ)*U^(d^2+3/2)) ∧
      |V (V (V Lhat)) q| ≤ C*(U^(3*d^2+3) + W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3)*U^(-(1/2):ℝ)) ∧
      |V (V (V (V R))) q| ≤ C*(U^(4*d^2+5) + U^(d^2+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3))) :
    ∃ U > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∃ δ₀ > 0, ∀ eps ∈ Ioo (0:ℝ) (min δ₀ (eps1 uIn)),
    let c := b0c n
    let t := uEps eps
    let G := regionIEps uIn t c Λ eps
    let B := firstStrip c Λ uIn eps
    ∃ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ G Ω r φ ∧
    HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ ∧
    (∀ v, (t,v) ∈ G →
      r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
    ∃ δ > 0,
      let Q := B ∩ Prod.snd ⁻¹' Icc (t-δ) (t+δ)
      let L := fun p => Real.log (Ω p)
      B ∩ Prod.snd ⁻¹' {t} ⊆ Q ∧ IsDoubleNullSolution 3 Λ Q Ω r φ ∧
      ∀ A ⊆ Q, UniqueDiffOn ℝ A → ∀ p ∈ B ∩ Prod.snd ⁻¹' {t},
        (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
          Tendsto ((partialV A)^[k] φ) (𝓝[A] p) (𝓝 (((partialV Q)^[k] φ) p)) ∧
          Tendsto ((partialV A)^[k] L) (𝓝[A] p) (𝓝 (((partialV Q)^[k] L) p))) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
          Tendsto ((partialV A)^[k] r) (𝓝[A] p) (𝓝 (((partialV Q)^[k] r) p))) ∧
        (∀ i j : ℕ, i+j ≤ 3 →
          Tendsto ((partialU A)^[i] ((partialV A)^[j] r)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] r)) p)) ∧
          Tendsto ((partialU A)^[i] ((partialV A)^[j] φ)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] φ)) p)) ∧
          Tendsto ((partialU A)^[i] ((partialV A)^[j] L)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] L)) p))) := by
  let U₁ := hRR64B1.choose
  let e₁ := hRR64B1.choose_spec.2.choose
  have hU₁ : 0 < U₁ := hRR64B1.choose_spec.1
  have he₁ : 0 < e₁ := hRR64B1.choose_spec.2.choose_spec.1
  have hecap : e₁ ≤ 1/16 := hRR64B1.choose_spec.2.choose_spec.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,H₁⟩ :=
    hRR64B1.choose_spec.2.choose_spec.2.2
  obtain ⟨C,hC,hC23⟩ := hRR64B2SIDES
  obtain ⟨U₂,hU₂,e₂,he₂,_,HRegion⟩ := hSEAMC3RI
  let c := b0c n
  have hc₀ := (b0Par_c_pos n hn).ne'
  let Ubg := bgSourceCutoff hn hΛ
  let width := (curveCoeffEps c Λ 0)^(-(1/(c^2+1)))
  have hwidth : 0 < width := Real.rpow_pos_of_pos (rrP_curveCoefficient_pos hΛ) _
  let U := min (min Ubg (width/2)) (min U₁ U₂)
  refine ⟨U,lt_min (lt_min (bgSourceCutoff_pos hn hΛ) (half_pos hwidth))
    (lt_min hU₁ hU₂),?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hSb hCb
  have restrictU (u : ℝ) (h : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have huWidth : |uIn| < width := by
    rw [abs_of_neg hu.2]
    have h := (neg_le.mp hu.1).trans ((min_le_left _ _).trans (min_le_right Ubg (width/2)))
    linarith only [h,hwidth]
  have hBg := Prio12.rr64A_standingBackgroundNegative hn hΛ
    (restrictU Ubg ((min_le_left _ _).trans (min_le_left _ _))) hV₀ hSb hCb
  obtain ⟨e₃,he₃,hBand⟩ := seamC3S1_prescribedBandFromC23Rows hΛ hc₀ hu.2 huWidth
  let e := min e₁ (min e₂ e₃)
  refine ⟨e,lt_min he₁ (lt_min he₂ he₃),?_⟩
  intro eps he c' t G B
  have restrictE (ε : ℝ) (h : e ≤ ε) : eps ∈ Ioo (0:ℝ) (min ε (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min h le_rfl)⟩
  have he₁' := restrictE e₁ (min_le_left _ _)
  have he₂' := restrictE e₂ ((min_le_right _ _).trans (min_le_left _ _))
  have he₃' : eps ∈ Ioo (0:ℝ) e₃ :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hu₁ := restrictU U₁ ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨η,XL,Ωm,rm,φm,_,dev,_,hGU,hGD,hCentre,hCone,_,hBD,hB,hPower,_,_,_,_,
    source,z,hz,hSourceD,hSourceG',hSourceΩ',hSourceR',hSourceφ',hH,hMaps,_,_,hSmall,_⟩ :=
    H₁ uIn hu₁ V₀ hV₀ Ωb rb φb hSb hCb eps he₁'
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
    change b0c n^2 = _
    rw [b0Par_c_sq n hn]
    have hnn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hnn]
  obtain ⟨ΩI,rI,φI,hI,hCentreI,hConeI,_,_,_,_,_,_,_,_,_⟩ :=
    HRegion c hc uIn (restrictU U₂ ((min_le_right _ _).trans (min_le_right _ _))) eps he₂'
  have hSourceG : source.domainEps = G := hSourceG'
  have hSourceR : EqOn dev.radius source.radiusEps G := hSourceR'
  have ha : t < 0 := uEps_neg he.1
  have htop : t < vCurveEps c Λ eps t := source.hab
  have hce : cEps c eps ≠ 0 := by
    have heps : eps < 1 := he₁'.2.trans_le ((min_le_left _ _).trans (hecap.trans (by norm_num)))
    change (1-eps)*c ≠ 0
    exact mul_ne_zero (sub_ne_zero.mpr heps.ne') (b0Par_c_pos n hn).ne'
  have htopNeg : vCurveEps c Λ eps t < 0 := vCurveEps_neg c Λ eps t hΛ hce ha
  have haG : (t,t) ∈ G := hSourceG ▸ source.coneEps t ⟨le_rfl,htop.le⟩
  have hDevG := isDoubleNullSolution_mono dev.solution hGD hGU
  have hSame := prescribedRegionI_eq_of_C2 hΛ ha haG.1 htop
    (gtContU_solution_two hI) (gtContU_solution_two hDevG) hCentreI hCentre
    (fun v hv => by
      have h := hSourceG ▸ source.coneEps v hv
      exact (hConeI v h).1.trans
        ((hBg (t,v) ⟨haG.1,hv.1,hv.2.trans_lt htopNeg⟩).2.1.symm.trans (hCone v h).1.symm))
    (fun v hv => by
      have h := hSourceG ▸ source.coneEps v hv
      have hφ := (hBg (t,v) ⟨haG.1,hv.1,hv.2.trans_lt htopNeg⟩).2.2
      rw [(hConeI v h).2,(hCone v h).2,hφ]
      rw [div_self (b0Par_c_pos n hn).ne',one_mul])
    (fun v hv => by
      have h : (t,v) ∈ G := hSourceG ▸ source.coneEps v hv
      rw [DoubleNull.partialV_congr hSourceR h,← hSourceG,source.dRadius_eq hv]
      exact source.dRadius_pos v hv)
  have hUnion : UniqueDiffOn ℝ (G ∪ B) := by
    rintro q (hq | hq)
    · exact (hGU q hq).mono subset_union_left
    · exact (hB.2.1 q hq).mono subset_union_right
  have hSol := isDoubleNullSolution_mono dev.solution (union_subset hGD hBD) hUnion
  have hRegion : IsDoubleNullSolution 3 Λ G dev.lapse dev.radius dev.scalar :=
    GarfProv.solution_congr (fun p hp => (hSame p hp).1.symm)
      (fun p hp => (hSame p hp).2.1.symm) (fun p hp => (hSame p hp).2.2.symm) hI
  have he16 : eps ≤ 1/16 := he₁'.2.le.trans ((min_le_left _ _).trans hecap)
  obtain ⟨hcl,hch⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hParam : (cEps c eps)^2 < 1 :=
    (rrP_parameterShifts hcl hch he.1.le he16).2.2.2.2.1.trans_lt hch
  have hPos (p : ℝ × ℝ) (hp : p ∈ G ∪ B) (hst : p.1 < p.2) : 0 < dev.radius p :=
    dev.positive p (union_subset hGD hBD hp) hst.ne
  have hRows := hC23 uIn hu₁ V₀ hV₀ Ωb rb φb hSb hCb eps he₁' dev.lapse dev.radius
    dev.scalar (gtContU_solution_two hSol) hCentre hCone source z hz hSourceD hSourceG' hSourceΩ' hSourceR' hSourceφ'
    hH hMaps
  refine ⟨dev.lapse,dev.radius,dev.scalar,hRegion,hCentre,hCone,?_⟩
  obtain ⟨δ,hδ,hCover,hClassical,hTrace⟩ :=
    hBand eps he₃' hParam (gtContU_solution_two hSol) hRegion hPos
      source z hz hB hPower hH (fun W hW => (hSmall W hW).1) hMaps C hC.le hRows
  refine ⟨δ,hδ,hCover,hClassical,?_⟩
  intro S hS hUnique p hp
  obtain ⟨hTrace₃,hTrace₄⟩ := hTrace S hS hUnique p hp
  refine ⟨?_,?_,?_⟩
  · intro k _ hk
    simpa only [zero_add, Function.iterate_zero, Function.id_def] using hTrace₃ 0 k (by simpa using hk)
  · intro k _ hk
    simpa only [zero_add, Function.iterate_zero, Function.id_def] using hTrace₄ 0 k (by simpa using hk)
  · intro i j hij
    exact ⟨hTrace₄ i j (hij.trans (by norm_num)),(hTrace₃ i j hij).1,(hTrace₃ i j hij).2⟩

end CriticalCollapse.NonColl
