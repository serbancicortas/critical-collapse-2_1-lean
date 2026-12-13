module

public import CriticalCollapse.Proofs.RrChainB.CurveConstructedContract
public import CriticalCollapse.Proofs.RrChainC.CurveLapseRemainderWeights

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set NCData Elem GammaCe Rrx294 RrChainA RrChainB Rij276 Ri211

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM §3.4, T2).
On the RR-64-A matching development, the physical signed lapse errors have
uniform first, second, and third power-chart remainder weights. The radius
and weighted scalar jets are read on the same development. At the anomaly
seam the clipped errors in this statement use the left-hand data. -/
theorem rrF1T2_matchingCurveRemainderWeights {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ η ∈ Ioc (0 : ℝ) 1,
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let m := 1/(2*(1-ce^2))
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      let ell := logLapseError D.OmegaEpsSq ce
      let dR := fun v => partialV D.domain D.radius (a,v)
      let ddR := fun v => partialV D.domain (partialV D.domain D.radius) (a,v)
      let h₁ := fun v => eps*(2-eps)*(ddR v/dR v)
      let h₂ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/dR v-
          (ddR v/dR v)^2)
      let h₃ := derivWithin h₂ (Icc a (epsilonSeam c Λ eps))
      ∀ u ∈ Icc uIn a,
        let v := vCurveEps c Λ eps u
        let p := (u,v)
        let W := |v|^(1/(2*m))
        let J := Icc (-|u|^(1/(2*m))) (-W)
        let R := fun V => D.radiusEps (u,outgoingPowerInverse m V)
        let P := fun V => D.phiEps (u,outgoingPowerInverse m V)
        let e₁ := partialV G ell p - (if a < v then h₁ v else 0)
        let e₂ := partialV G (partialV G ell) p - (if a < v then h₂ v else 0)
        let e₃ := partialV G (partialV G (partialV G ell)) p - (if a < v then h₃ v else 0)
        let j₁ := 2*m*W^(2*m-1)
        let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
        let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
        p ∈ G ∧
        |j₁*e₁| ≤ C*W^m ∧
        |j₂*e₁+j₁^2*e₂| ≤ C*W^(m-1) ∧
        |j₃*e₁+3*j₁*j₂*e₂+j₁^3*e₃| ≤ C*W^(m-2) ∧
        |derivWithin R J (-W)| ≤ C*W^(2*m-1) ∧
        |iteratedDerivWithin 2 R J (-W)| ≤ C*W^(2*m-2) ∧
        |iteratedDerivWithin 3 R J (-W)| ≤ C*W^(2*m-3) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          Real.sqrt (D.radiusEps p)*|iteratedDerivWithin j P J (-W)| ≤ C*W^(m-j) := by
  obtain ⟨Ca,hCa,Cg,hCg,Cp,hCp,Cf,hCf,Cr,hCr,Cφ,hCφ,CFx,hCFx,
    C₁,hC₁,C₂,hC₂,C₃,hC₃,HS⟩ := rr64A_constructedSourceContract hn hΛ
  obtain ⟨B,hB,HB⟩ := rrF1T2_uniformCurveLapseCoefficient hn hΛ
  intro η hη
  obtain ⟨CC,hCC,CB,hCB,CD,hCD,CE,hCE,CE2,hCE2,CF,hCF,CG,hCG,
    U₀,hU₀,e₀,he₀,H⟩ := HS η hη
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) Λ 0)^(-4/7:ℝ)
  let U := min (min U₀ uA) 1
  let eP := min (1/16 : ℝ) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))
  let E := min e₀ eP
  let A := max C₁ (max C₂ C₃)
  let Q := A*B + |Λ|/2
  let N := 2*(n:ℝ)
  let C := Cr+Cφ+N*Q+2*N^2*Q+5*N^3*Q
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hA : 0 < A := hC₁.trans_le (le_max_left _ _)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hC : 0 < C := by dsimp [C,N]; positivity
  have huA : 0 < uA := by
    dsimp only [uA]
    exact Real.rpow_pos_of_pos (mul_pos (by positivity) (rrP_curveCoefficient_pos hΛ)) _
  refine ⟨U,lt_min (lt_min hU₀ huA) one_pos,E,lt_min he₀ (by dsimp [eP]; positivity),
    C,hC,?_⟩
  intro c hc uIn huIn eps he a G ce m
  have huIn' : uIn ∈ Ico (-(min U₀ uA)) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1,huIn.2⟩
  have he₀' : eps ∈ Ioo 0 (min e₀ (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have heP : eps ∈ Ioc 0 eP := ⟨he.1,(he.2.trans_le
    ((min_le_left _ _).trans (min_le_right _ _))).le⟩
  have he16 : eps ≤ 1/16 := heP.2.trans (min_le_left _ _)
  obtain ⟨M,hM,HM⟩ := H uIn huIn'
  obtain ⟨D,hDB,hDG,hΩb,hRb,hPb,hCenter,hCenterE,_,hJets,hSigned,_⟩ :=
    HM c hc eps he₀'
  have hCenterG : HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hDG
    rwa [← hDG]
  refine ⟨D,hDB,hDG,hCenter,hCenterG,?_⟩
  intro ell dR ddR h₁ h₂ h₃ u hu v p W J R P e₁ e₂ e₃ j₁ j₂ j₃
  let x := ce^2
  have hu0 : u < 0 := hu.2.trans_lt (uEps_neg he.1)
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    have hUlim : U ≤ 1 := min_le_right _ _
    linarith only [huIn.1,hu.1,hUlim]
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc0 hc1 he.1.le he16
  have hxlo : (3/4:ℝ) < x := hPar.2.2.2.1
  have hxhi : x < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hDen : 0 < 2*(1-x) := by linarith only [hxhi]
  have hm : 1 ≤ m := (le_div_iff₀ hDen).2 (by linarith only [hxlo])
  have hmN : m ≤ n := by
    apply (div_le_iff₀ hDen).2
    have hEq : (n:ℝ)*(2*(1-c^2)) = 1 := by rw [hc]; field_simp; ring
    have hGap : 2*(1-c^2) ≤ 2*(1-x) := by linarith only [hPar.2.2.2.2.1]
    calc
      (1:ℝ) = (n:ℝ)*(2*(1-c^2)) := hEq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hGap hn0.le
  have hIdx : 2*m*(1-x) = 1 := by
    change 2*(1/(2*(1-x)))*(1-x) = 1
    field_simp [ne_of_gt (sub_pos.mpr hxhi)]
  have hv0 : v < 0 := vCurveEps_neg c Λ eps u hΛ
    (sq_pos_iff.mp (show 0 < ce^2 by linarith only [hxlo])) hu0
  have hv1 : |v| ≤ 1 := by
    have hh : uIn ∈ Ico (-(min 1 uA)) 0 := by
      refine ⟨?_,huIn.2⟩
      exact (neg_le_neg (le_min (min_le_right _ _)
        ((min_le_left _ _).trans (min_le_right _ _)))).trans huIn.1
    have hvHalf := ((rr64A_sourceCurveCutoff hn hΛ).2 c hc uIn hh eps heP u hu).2
    linarith only [hvHalf,hu1]
  have hW : 0 < W := Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne) _
  have hW1 : W ≤ 1 := Real.rpow_le_one (abs_nonneg _) hv1 (by positivity)
  obtain ⟨hK,hKB,hCurve⟩ := HB c eps m hc he.1.le he16 hm hIdx
  have hY : W^(2*m) = |v| := by
    dsimp only [W]
    rw [← Real.rpow_mul (abs_nonneg v),div_mul_cancel₀ _ (by positivity)]
    exact Real.rpow_one _
  have hWm : |v|^(-1/2:ℝ) = W^(-m) := by
    rw [← hY,← Real.rpow_mul hW.le]
    congr 1
    ring
  obtain ⟨hp,hOne,_,_,hTwo,_,hThree,_⟩ := hSigned u hu
  have grow {b d : ℝ} (h : b ≤ d) {w f : ℝ} (hw : 0 ≤ w) (hf : f ≤ b*w) :
      f ≤ d*w := hf.trans (mul_le_mul_of_nonneg_right h hw)
  have hOne' : |e₁| ≤ A*|u|^(3/2+(x+1)/2-x*(x+1))*W^(-m) := by
    rw [← hWm, mul_assoc]
    apply grow (le_max_left _ _) (by positivity)
    exact hOne.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le)
  have hTwo' : |e₂+Λ/2| ≤ A*(|u|/W^(2*m))^(x+1) := by
    rw [hY]
    apply grow ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    simpa only [e₂,sub_add_eq_add_sub] using hTwo
  have hThree' : |e₃| ≤ A*(|u|^(x+1)*(W^(2*m))^(-x-2)) := by
    rw [hY]
    exact grow ((le_max_right _ _).trans (le_max_right _ _)) (by positivity) hThree
  have hBounds := rrF1T2_curveLapseRemainderWeights hm hmN (sq_nonneg ce) hIdx
    (abs_pos.mpr hu0.ne) hu1 hW hW1 hK hA.le (hCurve u) hOne' hTwo' hThree'
  have hKQ : A*((((curveCoeffEps c Λ eps)^(1/(2*m)))⁻¹)+
      ((curveCoeffEps c Λ eps)^(1/(2*m)))^(-m))+|Λ|/2 ≤ Q := by
    exact add_le_add (mul_le_mul_of_nonneg_left hKB hA.le) le_rfl
  have hN₀ : 0 ≤ N := by dsimp only [N]; positivity
  have hQ₁ : 0 ≤ N*Q := by positivity
  have hQ₂ : 0 ≤ 2*N^2*Q := by positivity
  have hQ₃ : 0 ≤ 5*N^3*Q := by positivity
  have hCq₁ : N*Q ≤ C := by dsimp only [C]; linarith only [hCr,hCφ,hQ₂,hQ₃]
  have hCq₂ : 2*N^2*Q ≤ C := by dsimp only [C]; linarith only [hCr,hCφ,hQ₁,hQ₃]
  have hCq₃ : 5*N^3*Q ≤ C := by dsimp only [C]; linarith only [hCr,hCφ,hQ₁,hQ₂]
  have hCrC : Cr ≤ C := by dsimp only [C]; linarith only [hCφ,hQ₁,hQ₂,hQ₃]
  have hCφC : Cφ ≤ C := by dsimp only [C]; linarith only [hCr,hQ₁,hQ₂,hQ₃]
  obtain ⟨⟨hr₁,hr₂,hr₃,_⟩,_,_,hφ,_⟩ := hJets u hu
  refine ⟨hp,?_,?_,?_,?_,?_,?_,?_⟩
  · exact grow ((mul_le_mul_of_nonneg_left hKQ hN₀).trans hCq₁) (by positivity) hBounds.1
  · have h := mul_le_mul_of_nonneg_left hKQ (show 0 ≤ 2*N^2 by positivity)
    exact grow (h.trans hCq₂) (by positivity) hBounds.2.1
  · have h := mul_le_mul_of_nonneg_left hKQ (show 0 ≤ 5*N^3 by positivity)
    exact grow (h.trans hCq₃) (by positivity) hBounds.2.2
  · apply grow hCrC (by positivity)
    simpa only [neg_neg] using hr₁
  · apply grow hCrC (by positivity)
    simpa only [neg_neg] using hr₂
  · apply grow hCrC (by positivity)
    simpa only [neg_neg] using hr₃
  · intro j hj₁ hj₃
    apply grow hCφC (by positivity)
    simpa only [neg_neg] using (hφ j hj₁ hj₃).2

end CriticalCollapse.RrChainC
