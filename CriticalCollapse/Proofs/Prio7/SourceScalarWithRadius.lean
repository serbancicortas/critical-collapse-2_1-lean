module

public import CriticalCollapse.Proofs.Prio7.ClippedFirstScalarTransport
public import CriticalCollapse.Proofs.Prio7.OutgoingPaperChart
public import CriticalCollapse.Proofs.Prio7.ClippedScalarConeTrace
public import CriticalCollapse.Proofs.Prio7.ClippedFirstLapse
public import CriticalCollapse.Proofs.Prio7.ClippedLapseWeight
public import CriticalCollapse.Proofs.RrChainA.ClippedWaveMajorant
public import CriticalCollapse.Proofs.RrChainA.OutgoingLapseMajorant
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.Prio7
open Set Filter Topology MeasureTheory DoubleNull NCData Elem GammaCe Ri211
open RiEps RrChainA GarfExact Rij276 CentreExt MiscBGB Rrx294
open scoped Topology

/-- R63B-4 K1c (RR-63B-STEPS §5.2). Bound the three weighted scalar wave terms at one source point. -/
private theorem clippedFirstWaveMajorant {R X H Ω Λ F f ru rv w A E M : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) (_hX : 0 ≤ X) (hH : 0 ≤ H) (hH1 : H ≤ 1)
    (_hA : 0 ≤ A) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hΩ : 0 ≤ Ω) (hΩb : Ω ≤ A*X) (hF : |F| ≤ 256*A*R*X)
    (hf : |f| ≤ E*(R*H)) (hru : |ru| ≤ M) (hrv : |rv| ≤ 1)
    (hw : w = F/(2*Real.sqrt R) + (Λ/4)*f*Real.sqrt R*Ω -
      f*ru*rv/(4*R*Real.sqrt R)) :
    |w| ≤ (128*A+|Λ| *E*A)*(Real.sqrt R*X) + E*M*(H/Real.sqrt R) := by
  let S := Real.sqrt R
  have hS : 0 < S := Real.sqrt_pos.mpr hR
  have hS2 : S^2 = R := Real.sq_sqrt hR.le
  change w = F/(2*S)+(Λ/4)*f*S*Ω-f*ru*rv/(4*R*S) at hw
  have hforce : |F/(2*S)| ≤ 128*A*(S*X) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*S)]
    apply (div_le_iff₀ (by positivity : 0 < 2*S)).2
    calc
      |F| ≤ 256*A*R*X := hF
      _ = 128*A*(S*X)*(2*S) := by rw [← hS2]; ring
  have hfE : |f| ≤ E := hf.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      ((mul_le_mul hR1 hH1 hH zero_le_one)) hE)
  have hlapse : |(Λ/4)*f*S*Ω| ≤ |Λ| *E*A*(S*X) := by
    rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
      abs_of_pos hS,abs_of_nonneg hΩ]
    calc
      _ ≤ |Λ| *E*S*(A*X) := by gcongr; linarith [abs_nonneg Λ]
      _ = _ := by ring
  have hproduct : |f*ru*rv/(4*R*S)| ≤ E*M*(H/S) := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*R*S)]
    apply (div_le_iff₀ (by positivity : 0 < 4*R*S)).2
    calc
      _ ≤ (E*(R*H))*M*1 := by gcongr
      _ ≤ 4*((E*(R*H))*M) := by linarith [mul_nonneg (mul_nonneg hE (mul_nonneg hR.le hH)) hM]
      _ = _ := by field_simp
  rw [hw]
  calc
    _ ≤ |F/(2*S)+(Λ/4)*f*S*Ω| + |f*ru*rv/(4*R*S)| := abs_sub _ _
    _ ≤ (|F/(2*S)|+|(Λ/4)*f*S*Ω|) + |f*ru*rv/(4*R*S)| := by
      exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (128*A+|Λ| *E*A)*(S*X)+E*M*(H/S) := by
      linarith only [hforce,hlapse,hproduct]

/-- Convert the two integrated first scalar bounds back to the weighted product. -/
private theorem sourceClippedScalarBackConversion {G : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} {n : ℕ} {ce δ B E J BOut : ℝ}
    (hUD : UniqueDiffOn ℝ G) (hR2 : ContDiffOn ℝ 2 r G)
    {p : ℝ × ℝ} (hp : p ∈ G) (hR0 : 0 < r p)
    (hU0 : 0 < |p.1|) (hU1 : |p.1| ≤ 1) (hδ1 : δ ≤ 1)
    (hB : 0 < B) (hE : 0 ≤ E) (hJ : 0 < J)
    (hBOut : BOut = (4*(n:ℝ)+20)*B+2*E+2*J)
    (hCoeff : B/(1-ce^2) ≤ 2*(n:ℝ)*B)
    (hRU : |partialU G r p| ≤ 3/4) (hRV : |partialV G r p| ≤ 3/4) :
    let f := fun q => φ q-phi ce q
    let X := |p.1| /|p.2|
    let W := |p.1| *X^(ce^2)+|p.1|^δ
    let w := weightedScalar r φ ce
    ContDiffOn ℝ 2 f G →
    |f p| ≤ E*(r p*|p.1|^δ) →
    |partialU G f p| ≤ (B/(1-ce^2))*|p.1|+(8*B+E/2)*|p.1|^δ →
    |partialV G f p| ≤ B*X^(ce^2)*|p.1|+(8*B+E/2)*|p.1|^δ+J*W →
    |f p| ≤ BOut*r p*|p.1|^δ ∧
    |partialU G w p| ≤ BOut*Real.sqrt (r p)*|p.1|^δ ∧
    |partialV G w p| ≤ BOut*Real.sqrt (r p)*W ∧
    |partialU G f p| ≤ BOut*|p.1|^δ ∧ |partialV G f p| ≤ BOut*W := by
  intro f X W w hF hValue huJet hvJet
  have huPow : |p.1| ≤ |p.1|^δ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hU0 hU1 hδ1
  have hK : (2*(n : ℝ)+8)*B + E/2 + J + B + E ≤ BOut := by
    rw [hBOut]
    nlinarith only [hB.le,hJ.le,hE,
      mul_nonneg (show 0 ≤ (n : ℝ) by positivity) hB.le]
  have huJ : |partialU G f p| ≤ ((2*(n : ℝ)+8)*B+E/2)*|p.1|^δ := by
    refine huJet.trans ?_
    calc
      _ ≤ (2*(n : ℝ)*B)*|p.1|^δ+(8*B+E/2)*|p.1|^δ :=
        add_le_add_left (mul_le_mul hCoeff huPow (abs_nonneg _) (by positivity)) _
      _ = _ := by ring
  have h₁ : |p.1| *X^(ce^2) ≤ W := le_add_of_nonneg_right (by positivity)
  have h₂ : |p.1|^δ ≤ W := le_add_of_nonneg_left (by dsimp [X]; positivity)
  have hvJ : |partialV G f p| ≤ (9*B+E/2+J)*W := by
    refine hvJet.trans ?_
    calc
      _ = B*(|p.1| *X^(ce^2))+(8*B+E/2)*|p.1|^δ+J*W := by dsimp [X]; ring
      _ ≤ B*W+(8*B+E/2)*W+J*W :=
        add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hB.le)
          (mul_le_mul_of_nonneg_left h₂ (by positivity))) _
      _ = _ := by ring
  have hValueCoeff : E ≤ BOut := by
    rw [hBOut]; nlinarith only [hB.le,hJ.le,hE,
      mul_nonneg (show 0 ≤ (n : ℝ) by positivity) hB.le]
  have hRneg := hR0.ne'
  have hCorrection (x : ℝ) (hx : |x| ≤ 3/4) :
      |x*f p/(2*Real.sqrt (r p))| ≤ E*Real.sqrt (r p)*|p.1|^δ := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.sqrt (r p))]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt (r p))).2
    have hh := mul_le_mul (hx.trans (by norm_num : (3:ℝ)/4 ≤ 1))
      hValue (abs_nonneg _) zero_le_one
    rw [one_mul] at hh
    have hh' : E*Real.sqrt (r p)*|p.1|^δ*(2*Real.sqrt (r p)) =
        2*(E*(r p*|p.1|^δ)) := by
      calc
        _ = 2*(E*((Real.sqrt (r p))^2*|p.1|^δ)) := by ring
        _ = _ := by rw [Real.sq_sqrt hR0.le]
    rw [hh']
    linarith only [hh, show 0 ≤ E*(r p*|p.1|^δ) by positivity]
  have hKtU : (2*(n:ℝ)+8)*B+E/2+E ≤ BOut := by
    nlinarith only [hK,hJ.le,hB.le]
  have hKtV : 9*B+E/2+J+E ≤ BOut := by
    nlinarith only [hK,mul_nonneg (show 0 ≤ (n:ℝ) by positivity) hB.le]
  have hwU : |partialU G w p| ≤ BOut*Real.sqrt (r p)*|p.1|^δ := by
    change |partialU G (fun q => Real.sqrt (r q)*f q) p| ≤ _
    rw [sqrtProduct_partialU hUD (hR2.of_le (by norm_num)) (hF.of_le (by norm_num)) hp
      (fun hh => (hRneg hh).elim)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (r p)*(((2*(n:ℝ)+8)*B+E/2)*|p.1|^δ)+E*Real.sqrt (r p)*|p.1|^δ :=
        add_le_add (mul_le_mul_of_nonneg_left huJ (Real.sqrt_nonneg _)) (hCorrection _ hRU)
      _ = ((2*(n:ℝ)+8)*B+E/2+E)*Real.sqrt (r p)*|p.1|^δ := by ring
      _ ≤ _ := by gcongr
  have hwV : |partialV G w p| ≤ BOut*Real.sqrt (r p)*W := by
    change |partialV G (fun q => Real.sqrt (r q)*f q) p| ≤ _
    rw [sqrtProduct_partialV hUD (hR2.of_le (by norm_num)) (hF.of_le (by norm_num)) hp
      (fun hh => (hRneg hh).elim)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hWd : |p.1|^δ ≤ W := h₂
    calc
      _ ≤ Real.sqrt (r p)*((9*B+E/2+J)*W)+E*Real.sqrt (r p)*W :=
        add_le_add (mul_le_mul_of_nonneg_left hvJ (Real.sqrt_nonneg _))
          ((hCorrection _ hRV).trans (mul_le_mul_of_nonneg_left hWd (by positivity)))
      _ = (9*B+E/2+J+E)*Real.sqrt (r p)*W := by ring
      _ ≤ _ := by gcongr
  have hVal' := hValue.trans (mul_le_mul_of_nonneg_right hValueCoeff
    (show 0 ≤ r p*|p.1|^δ by positivity))
  refine ⟨hVal'.trans_eq (by ring),hwU,hwV,
    huJ.trans (by gcongr; linarith only [hKtU,hE]),
    hvJ.trans (by gcongr; linarith only [hKtV,hE])⟩

/-- Graph node R63B-4, K1a–f off the centre (RR-63B-STEPS §5.2).
The weighted and unweighted first scalar jets are estimated together on
the prescribed R63B-3 development using the Table T2 cone trace. The
radius and C0 lapse estimates on that same development are retained. -/
theorem r63b4_sourceScalarWithRadius {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ BOut > 0, ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
    let G := regionIEps uIn (uEps eps) c Λ eps
    let ce := cEps c eps
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
      (∀ v, (uEps eps,v) ∈ G →
        r (uEps eps,v) = bgSourceRadius hn hΛ uIn (uEps eps,v) ∧
        φ (uEps eps,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (uEps eps,v))) ∧
      (∀ p ∈ G, |p.1| ≤ 1 ∧ Ω p ≤ B*(|p.1| /|p.2|)^(ce^2) ∧
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ p.2-p.1 ∧
        |partialV G r p| ≤ 1 ∧ |partialU G r p| ≤ 1) ∧
      let δ := (1-ce^2)*(3+2*ce^2)/2
      ∀ p ∈ G, p.1 < p.2 →
        |φ p-GarfExact.phi ce p| ≤ BOut*r p*|p.1|^δ ∧
        |scalarForcing G r ce p| ≤ B*r p*(|p.1| /|p.2|)^(ce^2) ∧
        |partialU G (partialV G (weightedScalar r φ ce)) p| ≤
          B*(Real.sqrt (r p)*(|p.1| /|p.2|)^(ce^2)+|p.1|^δ/Real.sqrt (r p)) ∧
        |partialU G (weightedScalar r φ ce) p| ≤ BOut*Real.sqrt (r p)*|p.1|^δ ∧
        |partialV G (weightedScalar r φ ce) p| ≤
          BOut*Real.sqrt (r p)*(|p.1| *(|p.1| /|p.2|)^(ce^2)+|p.1|^δ) ∧
        |partialU G (fun q => φ q-GarfExact.phi ce q) p| ≤ BOut*|p.1|^δ ∧
        |partialV G (fun q => φ q-GarfExact.phi ce q) p| ≤
          BOut*(|p.1| *(|p.1| /|p.2|)^(ce^2)+|p.1|^δ) := by
  obtain ⟨C,hC,U,hU,e,he,hecap,H⟩ := r63b3_source hn hΛ
  obtain ⟨UT,hUT,eT,heT,_,HT⟩ := r63b1_source hn hΛ
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,HJ⟩ := r63b4_sourceWeightedScalarConeBound hn hΛ
  obtain ⟨US,hUS,HS⟩ := LocRi191.improveA3_small_rpow (2*C) 2
    (by positivity) (by norm_num)
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  let cut := min (min U UT) (min UJ (min US UO))
  let epsCut := min (min e eT) (min eJ (1/16))
  let E := 4*Real.sqrt C
  let B := 256*C+|Λ| *E*C+E*(C+1)
  have hB : 0 < B := by dsimp [B,E]; positivity
  let BOut := (4*(n : ℝ)+20)*B+2*E+2*J
  refine ⟨B,hB,BOut,by dsimp [BOut]; positivity,cut,
    lt_min (lt_min hU hUT) (lt_min hUJ (lt_min hUS hUO.1)),epsCut,
    lt_min (lt_min he heT) (lt_min heJ (by norm_num)),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hecap,?_⟩
  intro c hc uIn huRange eps heRange G ce
  have huIn := huRange.2
  have heps := heRange.1
  have hEps : eps < epsCut := heRange.2.trans_le (min_le_left _ _)
  have hu : |uIn| ≤ cut := by rw [abs_of_neg huIn]; linarith only [huRange.1]
  have hUO' : cut ≤ UO := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hOrder := HO c hc uIn ⟨(neg_le_neg hUO').trans huRange.1,huIn⟩ eps
    ⟨heps,lt_min (hEps.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (heRange.2.trans_le (min_le_right _ _))⟩
  have hIn := hOrder.1
  have he' : eps < e := hEps.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨Ω,r,φ,hs,hd,hcone,HE⟩ := H c hc uIn huIn
    (hu.trans ((min_le_left _ _).trans (min_le_left _ _))) eps heps he' hIn
  obtain ⟨S,hDom,hBg,_,hrB,hφB,_⟩ := HT c hc uIn huIn
    (hu.trans ((min_le_left _ _).trans (min_le_right _ _))) eps heps
    (hEps.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hIn
  let a := uEps eps
  let top := vCurveEps c Λ eps a
  have hCone (v : ℝ) (hv : v ∈ Icc a top) : (a,v) ∈ G :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  let T : NonCollapsingSolutionData a top eps Λ := { S with
    domainEps := G
    OmegaEpsSq := Ω
    radiusEps := r
    phiEps := φ
    solutionEps := hs
    coneEps := hCone
    radius_data := fun v hv => (hcone v (hCone v hv)).1.trans (hrB (S.cone v hv)).symm
    scalar_data := fun v hv => (hcone v (hCone v hv)).2.trans
      (congrArg (fun x => (1-eps)*x) (hφB (S.cone v hv)).symm)
    OmegaEps_vertex := (hd.2 _ (hCone a ⟨le_rfl,S.hab.le⟩) rfl).2.2.2.2.1
  }
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := by
    have hden : (0:ℝ) < 200*(n:ℝ)^2 := by positivity
    exact (he'.le.trans hecap).trans
      ((div_le_iff₀ hden).2 (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hd0 : 1/2 ≤ ce^2 := by linarith only [hShift.2.2.2.1]
  have hd1 : ce^2 ≤ 1 := hShift.2.2.2.2.1.trans hc1.le
  have hceAbs : |ce| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]; exact hd1
  have hseam := uEps_neg heps
  have hG0 : G ⊆ D0 := fun p hp =>
    ⟨hp.2.2.1,hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce (hp.2.1.trans_lt hseam))⟩
  let f := fun q => φ q-phi ce q
  let δ := (1-ce^2)*(3+2*ce^2)/2
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    positivity [sub_nonneg.mpr hd1]
  have hValue (p : ℝ × ℝ) (hp : p ∈ G) : |f p| ≤ E*(r p*|p.1|^δ) := by
    obtain ⟨_,_,_,_,_,hRlo,_,_,_,_,_,_,_,_,_,_,_,hEnergy,_⟩ := HE p hp
    have hR : 0 ≤ r p := (hd.1 p hp).1
    have hg₄ : p.2-p.1 ≤ 4*r p := by linarith only [hRlo]
    have hg : 0 ≤ p.2-p.1 := sub_nonneg.mpr (hG0 hp).1
    have huv := (hG0 hp).1
    have hu0 := huv.trans_lt (hG0 hp).2
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
      ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
    have hf : ContDiffOn ℝ 2 f G := (hs.2.2.2.2.1.of_le (by norm_num)).sub
      (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
    have hz : f (p.1,p.1) = 0 := by
      dsimp [f]
      rw [(hd.2 _ (hseg p.1 ⟨le_rfl,huv⟩) rfl).2.1,(garfExact_centre ce p.1 hu0).2.2.2.1]
      simp [phiCenterLog,ce]
    have hInt := Energy2.integral_partialV_segment hs.2.1 (hf.of_le (by norm_num))
      (a := p.1) (b := p.2) (u := p.1) (by simpa only [uIcc_of_le huv] using hseg)
    rw [hz,sub_zero,Prod.mk.eta] at hInt
    have hvalue : |f p| ≤ ∫ t in p.1..p.2, |partialV G f (p.1,t)| := by
      rw [← hInt]
      exact intervalIntegral.abs_integral_le_integral_abs huv
    apply hvalue.trans
    have ht : ContinuousOn (fun t => |partialV G f (p.1,t)|) (Icc p.1 p.2) :=
      ((contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.comp (by fun_prop) hseg).abs
    have hs2 := interval_schwarz huv (f := fun _ => (1:ℝ)) (g := fun t => |partialV G f (p.1,t)|)
      continuousOn_const ht
    simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one,sq_abs] at hs2
    have hIn0 : 0 ≤ ∫ s in p.1..min p.2 (uEps eps), (partialU G f (s,p.2))^2 :=
      intervalIntegral.integral_nonneg (le_min huv hp.2.1) (fun _ _ => sq_nonneg _)
    have hF : (∫ t in p.1..p.2, (partialV G f (p.1,t))^2) ≤ C*((p.2-p.1)*|p.1|^(2*δ)) := by
      change (∫ t in p.1..p.2, (partialV G f (p.1,t))^2) +
        (∫ s in p.1..min p.2 (uEps eps), (partialU G f (s,p.2))^2) ≤ _ at hEnergy
      linarith only [hEnergy,hIn0]
    have hR2 : (p.2-p.1)^2 ≤ (4*r p)^2 := (sq_le_sq₀ hg (by positivity)).2 hg₄
    have hpow : |p.1|^(2*δ) = (|p.1|^δ)^2 := by
      rw [← Real.rpow_two,← Real.rpow_mul (abs_nonneg p.1)]
      congr 1
      ring
    have hsq := hs2.trans (mul_le_mul_of_nonneg_left hF hg)
    have hbound := mul_le_mul_of_nonneg_right hR2
      (show 0 ≤ C*|p.1|^(2*δ) by positivity)
    dsimp only [E]
    apply (sq_le_sq₀ (intervalIntegral.integral_nonneg huv (fun _ _ => abs_nonneg _)) (by positivity)).1
    rw [hpow] at hsq hbound
    rw [show (4*Real.sqrt C*(r p*|p.1|^δ))^2 =
      (4*r p)^2*(Real.sqrt C)^2*(|p.1|^δ)^2 by ring, Real.sq_sqrt hC.le]
    nlinarith only [hsq,hbound]
  have hAbsU (p : ℝ × ℝ) (hp : p ∈ G) : |p.1| ≤ 1 := by
    have hbase := hu.trans (hUO'.trans (hUO.2.trans (by norm_num : (1:ℝ)/2 ≤ 1)))
    rw [abs_of_neg ((hG0 hp).1.trans_lt (hG0 hp).2),abs_of_neg huIn] at *
    linarith only [hp.1,hbase]
  have hrUall (p : ℝ × ℝ) (hp : p ∈ G) : |partialU G r p| ≤ C+1 := by
    have hu1 := hAbsU p hp
    let gap := p.2-p.1
    have hp0 := hG0 hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hU,_⟩ := HE p hp
    have hGap1 : gap ≤ 1 := by
      have hGapU : gap ≤ |p.1| := by
        rw [abs_of_neg (hp0.1.trans_lt hp0.2)]
        dsimp [gap]
        linarith only [hp0.2]
      exact hGapU.trans hu1
    have hsmall : gap*|p.1| ≤ 1 := by simpa only [one_mul] using mul_le_mul hGap1 hu1 (abs_nonneg p.1) zero_le_one
    have hUbound := hU.trans
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans
          (mul_le_of_le_one_right hC.le hsmall))
    have hsum := abs_sub (partialU G r p+1/2) (1/2)
    rw [add_sub_cancel_right, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hsum
    linarith only [hsum,hUbound]
  have hWave (p : ℝ × ℝ) (hp : p ∈ G) (hlt : p.1 < p.2) :
      |scalarForcing G r ce p| ≤ B*r p*(|p.1| /|p.2|)^(ce^2) ∧
      |partialU G (partialV G (weightedScalar r φ ce)) p| ≤
        B*(Real.sqrt (r p)*(|p.1| /|p.2|)^(ce^2)+|p.1|^δ/Real.sqrt (r p)) := by
    have hp0 := hG0 hp
    have hu1 := hAbsU p hp
    have hpH : |p.1|^δ ≤ 1 := Real.rpow_le_one (abs_nonneg _) hu1 hδ
    let X := |p.1| /|p.2|
    let gap := p.2-p.1
    have hg : 0 ≤ gap := sub_nonneg.mpr hp0.1
    have hX : 0 ≤ X^(ce^2) := Real.rpow_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) _
    obtain ⟨_,_,_,_,_,hRlo,hRhi,_,_,_,_,_,_,hV,_,hU,hErr,hEnergy,_,_,hΩb,_,_⟩ := HE p hp
    have hR : 0 ≤ r p := (hd.1 p hp).1
    have hg₄ : gap ≤ 4*r p := by dsimp [gap]; linarith only [hRlo]
    have hg₂ : gap^2 ≤ (4*r p)^2 := (sq_le_sq₀ hg (by positivity)).2 hg₄
    have hg₃ : gap^3 ≤ (4*r p)^3 := pow_le_pow_left₀ hg hg₄ 3
    have hV' : |partialV G r p-1/2| ≤ (64*C)*(r p)^2*X^(ce^2) := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₂ hX) hC.le
      have h' := mul_nonneg (show 0 ≤ 48*C*(r p)^2 by positivity) hX
      change _ ≤ C*(gap^2*X^(ce^2)) at hV
      nlinarith only [hV,h,h']
    have hU' : |partialU G r p+1/2| ≤ (64*C)*min ((r p)^2*X^(ce^2)) (r p*|p.1|) := by
      have hw₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₂ hX) hC.le
      have hw₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₄ (abs_nonneg p.1)) hC.le
      change _ ≤ C*min (gap^2*X^(ce^2)) (gap*|p.1|) at hU
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min (hU.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans ?_))
        (hU.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans ?_))
      · nlinarith only [hw₁,mul_nonneg (show 0 ≤ 48*C*(r p)^2 by positivity) hX]
      · nlinarith only [hw₂,mul_nonneg (show 0 ≤ 60*C*r p by positivity) (abs_nonneg p.1)]
    have hErr' : |r p-radius p| ≤ (64*C)*
        min ((r p)^3*X^(ce^2)) ((r p)^2*|p.1|) := by
      have hw₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₃ hX) hC.le
      have hw₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₂ (abs_nonneg p.1)) hC.le
      change |r p-radius p| ≤ C*min (gap^3*X^(ce^2)) (gap^2*|p.1|) at hErr
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min (hErr.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans ?_))
        (hErr.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans ?_))
      · nlinarith only [hw₁]
      · nlinarith only [hw₂,mul_nonneg (show 0 ≤ 48*C*(r p)^2 by positivity) (abs_nonneg p.1)]
    have hrU : r p ≤ |p.1| := by
      rw [abs_of_neg (hp0.1.trans_lt hp0.2)]
      linarith only [hRhi,hp0.1,hp0.2]
    have hRG : r p ≤ 2*radius p := by dsimp [radius]; linarith only [hRhi,hp0.1]
    have hUpos := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
    have hVpos := abs_pos.mpr hp0.2.ne
    have hVU : |p.2| ≤ |p.1| := by
      rw [abs_of_neg hp0.2,abs_of_neg (hp0.1.trans_lt hp0.2)]
      exact neg_le_neg hp0.1
    have hb := riaEs_background_weights hceAbs hp0
    have hRpos : 0 < r p := by linarith only [hlt,hRlo]
    have hF : |scalarForcing G r ce p| ≤ 256*C*r p*X^(ce^2) := by
      have hRGpos := (garfExact_radius_sign hp0).2.1.mpr hlt
      have HF := rr63aC1_forcing_algebra hR hRGpos (show 0 ≤ 64*C by positivity)
        hUpos hVpos hVU hd0 hrU hRG hV' hU' hErr' hb.1 (by simpa only [abs_mul] using hb.2.1)
      unfold scalarForcing
      convert HF using 1
      ring
    have hf := hValue p hp
    have hru := hrUall p hp
    have hrv : |partialV G r p| ≤ 1 := by
      have hrows := HE p hp
      obtain ⟨_,_,_,hvlo,hvhi,_⟩ := hrows
      rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans hvlo)]
      exact hvhi.trans (by norm_num)
    have hCB : 256*C ≤ B := by
      dsimp only [B]
      linarith only [show 0 ≤ |Λ| * E * C by dsimp [E]; positivity,
        show 0 ≤ E * (C+1) by dsimp [E]; positivity]
    refine ⟨hF.trans (by gcongr),?_⟩
    have hw := rr63aC1_weightedWave (c := ce) (LocRi191.gtContU_solution_two hs) hG0 hp hlt hRpos
    have hout := clippedFirstWaveMajorant hRpos (hrU.trans hu1) hX (by positivity) hpH
      hC.le (show 0 ≤ E by dsimp [E]; positivity) (show 0 ≤ C+1 by positivity)
      (hs.2.2.2.2.2.1 p hp).le hΩb (by simpa only [mul_assoc] using hF) hf hru hrv hw
    change _ ≤ B*(Real.sqrt (r p)*X^(ce^2)+|p.1|^δ/Real.sqrt (r p))
    apply hout.trans
    have hleft : 0 ≤ Real.sqrt (r p)*X^(ce^2) := by positivity
    have hright : 0 ≤ |p.1|^δ/Real.sqrt (r p) := by positivity
    dsimp only [B]
    nlinarith only [mul_nonneg (show 0 ≤ E*(C+1) by positivity) hleft,
      mul_nonneg (show 0 ≤ 256*C+|Λ| *E*C by positivity) hright,
      mul_nonneg (show 0 ≤ 128*C by positivity) hleft]
  have hRu (q : ℝ × ℝ) (hq : q ∈ G) : |partialU G r q+1/2| ≤ 1/4 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hrow,_⟩ := HE q hq
    have hq0 := hG0 hq
    have hqU : |q.1| ≤ US := by
      have huS := hu.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      rw [abs_of_neg (hq0.1.trans_lt hq0.2),abs_of_neg huIn] at *
      linarith only [hq.1,huS]
    have hSmall := HS |q.1| ⟨abs_nonneg _,hqU⟩
    rw [Real.rpow_two] at hSmall
    have hGap : q.2-q.1 ≤ |q.1| := by
      rw [abs_of_neg (hq0.1.trans_lt hq0.2)]
      linarith only [hq0.2]
    have hAux := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hGap (abs_nonneg q.1)) hC.le
    exact (hrow.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)).trans
      (by nlinarith only [hAux,hSmall])
  have hRU (q : ℝ × ℝ) (hq : q ∈ G) : |partialU G r q| ≤ 3/4 :=
    abs_le.mpr (by have hh := abs_le.mp (hRu q hq); constructor <;> linarith only [hh.1,hh.2])
  have hRV (q : ℝ × ℝ) (hq : q ∈ G) : |partialV G r q| ≤ 3/4 := by
    obtain ⟨_,_,_,hlo,hhi,_⟩ := HE q hq
    rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans hlo)]
    exact hhi
  have hF : ContDiffOn ℝ 2 f G := (hs.2.2.2.2.1.of_le (by norm_num)).sub
    (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
  have hR2 : ContDiffOn ℝ 2 r G := hs.2.2.2.1.of_le (by norm_num)
  have hPos (q : ℝ × ℝ) (hq : q ∈ G) : 0 ≤ r q := (hd.1 q hq).1
  have hGap (q : ℝ × ℝ) (hq : q ∈ G) : (q.2-q.1)/4 ≤ r q := by
    obtain ⟨_,_,_,_,_,hh,_⟩ := HE q hq
    exact hh
  have hCe1 : ce^2 < 1 := hShift.2.2.2.2.1.trans_lt hc1
  have hDen : 1 ≤ 2*(n : ℝ)*(1-ce^2) := by
    have hh : 2*(n : ℝ)*(1-c^2) = 1 := by rw [hc]; field_simp; ring
    nlinarith only [hh,mul_le_mul_of_nonneg_right hShift.2.2.2.2.1 (show 0 ≤ 2*(n : ℝ) by positivity)]
  have hCoeff : B/(1-ce^2) ≤ 2*(n : ℝ)*B := by
    apply (div_le_iff₀ (sub_pos.mpr hCe1)).2
    nlinarith only [mul_le_mul_of_nonneg_left hDen hB.le]
  have hδ1 : δ ≤ 1 := by
    have ha : 3/4 < ce^2 := hShift.2.2.2.1
    dsimp [δ]
    nlinarith only [mul_le_mul (show 1-ce^2 ≤ 1/4 by linarith only [ha])
      (show 3+2*ce^2 ≤ 5 by linarith only [hd1]) (by positivity : 0 ≤ 3+2*ce^2)
      (by norm_num : (0:ℝ) ≤ 1/4)]
  refine ⟨Ω,r,φ,hs,hd,hcone,?_,?_⟩
  · intro p hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hΩb,_,_⟩ := HE p hp
    have hCE : 0 ≤ E := by dsimp [E]; positivity
    have hCB : C ≤ B := by
      dsimp [B]
      calc
        C ≤ 256*C := by linarith only [hC]
        _ ≤ 256*C+|Λ| *E*C := le_add_of_nonneg_right (by positivity)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    obtain ⟨_,_,_,_,_,hRlo,hRhi,_⟩ := HE p hp
    have hGap0 : 0 ≤ p.2-p.1 := sub_nonneg.mpr (hG0 hp).1
    exact ⟨hAbsU p hp,hΩb.trans (mul_le_mul_of_nonneg_right hCB (by positivity)),
      hRlo,hRhi.trans (by linarith only [hGap0]),(hRV p hp).trans (by norm_num),
      (hRU p hp).trans (by norm_num)⟩
  intro δSource p hp hlt
  let b := min p.2 a
  let X := |p.1| /|p.2|
  let W := |p.1| *X^(ce^2)+|p.1|^δ
  let w := weightedScalar r φ ce
  have hp0 := hG0 hp
  have hR0 : 0 < r p := lt_of_lt_of_le (by linarith only [hlt]) (hGap p hp)
  have hU : p.1 ≤ b := le_min hp0.1 hp.2.1
  have hV : b ≤ p.2 := min_le_left _ _
  have hmono := (RrChainC.rr64bW_curveStrictMono hΛ hce).monotoneOn
  have hUpper (s : ℝ) (hs' : s ∈ Icc p.1 b) : p.2 ≤ vCurveEps c Λ eps s :=
    hp.2.2.2.trans (hmono (mem_Iic.mpr (hp.2.1.trans hseam.le))
      (mem_Iic.mpr (hs'.2.trans ((min_le_right _ _).trans hseam.le))) hs'.1)
  have hSegU (s : ℝ) (hs' : s ∈ Icc p.1 b) : (s,p.2) ∈ G :=
    ⟨hp.1.trans hs'.1,hs'.2.trans (min_le_right _ _),hs'.2.trans hV,hUpper s hs'⟩
  have hSegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hPi (t : ℝ) (ht : t ∈ Ioo p.1 p.2) : (p.1,t) ∈ closure (interior G) :=
    hOrder.2.2 (hSegV t ⟨ht.1.le,ht.2.le⟩)
  have hAnti : AntitoneOn (fun s => r (s,p.2)) (Icc p.1 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hR2.continuousOn.comp (by fun_prop) hSegU)
    · rw [interior_Icc]
      intro s hs'
      have hc' := hSegU s ⟨hs'.1.le,hs'.2.le⟩
      have hl : HasDerivWithinAt (fun x : ℝ => (x,p.2)) ((1:ℝ),0) (Icc p.1 b) s :=
        (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ p.2)
      have hv := ((hR2.differentiableOn (by norm_num) _ hc').hasFDerivWithinAt
        |>.comp_hasDerivWithinAt s hl hSegU).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
      exact hv.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs'
      have hq := hSegU s ⟨hs'.1.le,hs'.2.le⟩
      have hl : HasDerivWithinAt (fun x : ℝ => (x,p.2)) ((1:ℝ),0) (Icc p.1 b) s :=
        (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ p.2)
      have hv := ((hR2.differentiableOn (by norm_num) _ hq).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt s hl hSegU).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
      rw [hv.deriv]
      change partialU G r (s,p.2) ≤ 0
      have hh := abs_le.mp (hRu _ hq)
      linarith only [hh.2]
  have hMono : MonotoneOn (fun t => r (p.1,t)) (Icc p.1 p.2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hR2.continuousOn.comp (by fun_prop) hSegV)
    · rw [interior_Icc]
      intro t ht
      exact ((trace_hasDerivWithinAt hSegV
        (hR2.differentiableOn (by norm_num) _ (hSegV t ⟨ht.1.le,ht.2.le⟩))).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hq := hSegV t ⟨ht.1.le,ht.2.le⟩
      change 0 ≤ deriv (fun x => r (p.1,x)) t
      rw [((trace_hasDerivWithinAt hSegV (hR2.differentiableOn (by norm_num) _ hq)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).deriv]
      obtain ⟨_,_,_,hl,_⟩ := HE _ hq
      exact (by norm_num : (0:ℝ) ≤ 1/4).trans hl
  have hW : 0 ≤ W := by dsimp [W,X]; positivity
  have hBoundary : |partialV G w (b,p.2)| ≤ Real.sqrt (r p)*(J*W) := by
    by_cases hb : p.2 ≤ a
    · have hb' : b = p.2 := min_eq_left hb
      have hq := hSegU b ⟨hU,le_rfl⟩
      rw [hb'] at hq ⊢
      have hz := (hd.1 _ hq).2.mpr rfl
      change |partialV G (fun q => Real.sqrt (r q)*f q) (p.2,p.2)| ≤ _
      rw [sqrtProduct_partialV hs.2.1 (hR2.of_le (by norm_num)) (hF.of_le (by norm_num)) hq
        (fun hh => abs_eq_zero.mp (le_antisymm (by simpa [hh] using hValue _ hq) (abs_nonneg _))),hz]
      simp only [Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero,abs_zero]
      positivity
    · have hb' : b = a := min_eq_right (le_of_not_ge hb)
      have hpTop : p.2 ≤ top := hp.2.2.2.trans
        (hmono (mem_Iic.mpr (hp.2.1.trans hseam.le)) (mem_Iic.mpr hseam.le) hp.2.1)
      have htrace := HJ c eps uIn top hc heps (hEps.le.trans ((min_le_right _ _).trans (min_le_left _ _))) huIn
        (hu.trans ((min_le_right _ _).trans (min_le_left _ _))) T hDom hBg hG0 p hp
        (lt_of_not_ge hb) hpTop (hGap p hp)
      rw [hb']
      change |partialV G w (a,p.2)| ≤ J*Real.sqrt (r p)*W at htrace
      exact htrace.trans_eq (by ring)
  have hz := (hd.1 _ (hSegV p.1 ⟨le_rfl,hp0.1⟩)).2.mpr rfl
  have hVal (q : ℝ × ℝ) (hq : q ∈ G) : |f q| ≤ 2*(E/2)*r q*|q.1|^δ :=
    (hValue q hq).trans_eq (by ring)
  obtain ⟨huJet,hvJet⟩ := r63b4_clippedFirstScalarTransport
    hs.2.1 hR2 hF hlt hp0.2 hU hV ⟨sq_nonneg _,hCe1⟩ hδ hB.le hB.le
    (by dsimp [E]; positivity : 0 ≤ E/2)
    hSegU hSegV hPi hGap hPos
    (fun s hs' => hAnti ⟨le_rfl,hU⟩ hs' hs'.1)
    (fun t ht => hMono ht ⟨hp0.1,le_rfl⟩ ht.2) hRU hRV hVal hz
    (fun q hq hq' => (hWave q hq hq').2.trans_eq (by ring)) hBoundary
  obtain ⟨hC0,hUw,hVw,hUφ,hVφ⟩ := sourceClippedScalarBackConversion hs.2.1 hR2 hp hR0
    (abs_pos.mpr (hp0.1.trans_lt hp0.2).ne) (hAbsU p hp) hδ1 hB
    (show 0 ≤ E by dsimp [E]; positivity) hJ rfl hCoeff (hRU p hp) (hRV p hp)
    hF (hValue p hp) huJet hvJet
  exact ⟨hC0,(hWave p hp hlt).1,(hWave p hp hlt).2,hUw,hVw,hUφ,hVφ⟩

end CriticalCollapse.Prio7
