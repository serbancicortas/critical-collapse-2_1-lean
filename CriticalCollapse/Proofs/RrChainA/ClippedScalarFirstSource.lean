module

public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.Rij276.WeightedWave
public import CriticalCollapse.Proofs.Ri211.IntegralTools
public import CriticalCollapse.Proofs.RrChainA.ClippedOutgoingTransport
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarCarrier
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarBackConversion

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter MeasureTheory DoubleNull GarfExact NCData Elem Ri211 MiscBGB Rij276 Rrx294
open scoped Topology

/-- R63B-4 K1c (RR-63B-STEPS L202): on the initial unit-radius
range the weighted wave equation has its two source weights using
only a crude lapse comparison. -/
private theorem clippedWaveMajorant {R X H Ω Λ F f ru rv w A E M : ℝ}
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

/-- R63B-4 K1d: the nondegenerate epsilon region has dense interior.
The proof uses a point strictly above the centre and the strict
vertical margin below the curve at a point of the outgoing segment. -/
private theorem weightedRegionClosure {uIn seam c Λ eps : ℝ}
    (hIn : uIn < seam) (hseam : seam < 0) (hΛ : Λ < 0) (hc : cEps c eps ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ regionIEps uIn seam c Λ eps) (hlt : p.1 < p.2) :
    regionIEps uIn seam c Λ eps ⊆ closure (interior (regionIEps uIn seam c Λ eps)) := by
  let G := regionIEps uIn seam c Λ eps
  let K := curveCoeffEps c Λ eps
  let d := (cEps c eps)^2
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have heq : G = regionK d K uIn ∩ {q | q.1 ≤ seam} := by
    ext q
    change (uIn ≤ q.1 ∧ q.1 ≤ seam ∧ q.1 ≤ q.2 ∧ q.2 ≤ vCurveEps c Λ eps q.1) ↔
      (uIn ≤ q.1 ∧ q.1 < 0 ∧ q.1 ≤ q.2 ∧ q.2 ≤ -(K*|q.1|^(d+2))) ∧ q.1 ≤ seam
    rw [rrP_curveFormula hc]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans_lt hseam,h.2.2.1,h.2.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2.1,h.1.2.2.2⟩⟩
  have hConv : Convex ℝ G := by
    rw [heq]
    exact (Riasm275.MetricBridge.convex_region (sq_nonneg _) hK.le).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ seam)
  let g := vCurveEps c Λ eps
  have hCont : Continuous g := by
    rw [show g = fun u => -(K*|u|^(d+2)) from funext (rrP_curveFormula hc)]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (show 0 ≤ d+2 by dsimp [d]; positivity)))).neg
  let t := (p.1+p.2)/2
  have ht1 : p.1 < t := by dsimp [t]; linarith only [hlt]
  have ht2 : t < g p.1 := (by dsimp [t]; linarith only [hlt] : t < p.2).trans_le hp.2.2.2
  have hNear : {w : ℝ | w < t ∧ t < g w} ∈ 𝓝 p.1 :=
    ((isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt continuous_const hCont)).mem_nhds ⟨ht1,ht2⟩
  have hcl : p.1 ∈ closure (Ioo uIn seam) := by
    rw [closure_Ioo hIn.ne]
    exact ⟨hp.1,hp.2.1⟩
  have : NeBot (nhdsWithin p.1 (Ioo uIn seam)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hh : ∀ᶠ w in nhdsWithin p.1 (Ioo uIn seam),
      w < t ∧ t < g w ∧ w ∈ Ioo uIn seam := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hNear,eventually_mem_nhdsWithin] with w hw hw'
    exact ⟨hw.1,hw.2,hw'⟩
  obtain ⟨w,hwt,htg,hw⟩ := hh.exists
  let O : Set (ℝ × ℝ) := {q | uIn < q.1 ∧ q.1 < seam ∧ q.1 < q.2 ∧ q.2 < g q.1}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd (hCont.comp continuous_fst))))
  have hsub : O ⊆ G := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  have hN : (interior G).Nonempty := ⟨(w,t),hO.subset_interior_iff.mpr hsub ⟨hw.1,hw.2,hwt,htg⟩⟩
  exact fun _ hq => GT03.mem_closure_interior_of_convex hConv hN hq

/-- R63B-4 K1a–K1f (arXiv v1 L.1186–1199):
the scalar value, weighted wave, and both first derivatives on one
prescribed mixed development. The common cutoffs precede the family. -/
theorem r63b4_scalarFirst_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
    let G := regionIEps uIn (uEps eps) c Λ eps
    let ce := cEps c eps
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
      (∀ v, (uEps eps,v) ∈ G →
        r (uEps eps,v) = bgSourceRadius hn hΛ uIn (uEps eps,v) ∧
        φ (uEps eps,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (uEps eps,v))) ∧
      let δ := (1-ce^2)*(3+2*ce^2)/2
      let f := fun q => φ q-phi ce q
      let W := weightedScalar r φ ce
      ∀ p ∈ G,
        let HU := |p.1|^δ
        let HV := |p.1| *(|p.1|/|p.2|)^(ce^2)+HU
        |f p| ≤ A*(r p*HU) ∧
        |scalarForcing G r ce p| ≤ A*r p*(|p.1|/|p.2|)^(ce^2) ∧
        (p.1 < p.2 → |partialU G (partialV G W) p| ≤
          A*(Real.sqrt (r p)*(|p.1|/|p.2|)^(ce^2)+HU/Real.sqrt (r p))) ∧
        |partialU G W p| ≤ A*Real.sqrt (r p)*HU ∧
        |partialV G W p| ≤ A*Real.sqrt (r p)*HV ∧
        |partialU G f p| ≤ A*HU ∧ |partialV G f p| ≤ A*HV ∧
        |p.1| ≤ 1 ∧ Ω p ≤ A*(|p.1|/|p.2|)^(ce^2) := by
  obtain ⟨C,hC,U,hU,e,he,hecap,H⟩ := r63b3_source hn hΛ
  let E := 4*Real.sqrt C
  let B := 128*C+|Λ| *E*C+E*(C+1)
  let T := max B E
  have hB : 0 < B := by dsimp [B,E]; positivity
  have hT : 0 < T := hB.trans_le (le_max_left _ _)
  let BOut := (4*(n : ℝ)+8)*T
  obtain ⟨UC,hUC,eC,heC,_,HC⟩ := r63b4_sourceConeCarrier hn hΛ
  obtain ⟨BI,hBI,UI,hUI,eI,heI,_,HI⟩ := r63b4_incomingScalarOnRegion hn hΛ
  let BIn := BI+8*T
  let J := max BOut BIn
  let A := E+B+J+(C+1)*E/2+256*C
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hBOut : 0 ≤ BOut := by dsimp [BOut]; positivity
  have hBIn : 0 ≤ BIn := by dsimp [BIn]; positivity
  have hJ := hBOut.trans (le_max_left BOut BIn)
  have hM : 0 ≤ C+1 := by positivity
  have hME : 0 ≤ (C+1)*E/2 := by positivity
  have hA : 0 < A := by dsimp [A]; linarith
  refine ⟨A,hA,min (min U 1) (min UC UI),lt_min (lt_min hU zero_lt_one) (lt_min hUC hUI),
    min e (min eC eI),lt_min he (lt_min heC heI),(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn huIn hu eps heps he' hIn G ce
  have huBase := hu.trans (min_le_left (min U 1) (min UC UI))
  have huTail := hu.trans (min_le_right (min U 1) (min UC UI))
  have heTail := he'.trans_le (min_le_right e (min eC eI))
  have heBase := he'.trans_le (min_le_left e (min eC eI))
  obtain ⟨Ω,r,φ,hs,hd,hcone,HE⟩ := H c hc uIn huIn
    (huBase.trans (min_le_left _ _)) eps heps heBase hIn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := by
    have hden : (0:ℝ) < 200*(n:ℝ)^2 := by positivity
    exact (heBase.le.trans hecap).trans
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
    have hbase := huBase.trans (min_le_right U 1)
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
  have hWaveRows (p : ℝ × ℝ) (hp : p ∈ G) (hlt : p.1 < p.2) :
      |scalarForcing G r ce p| ≤ 256*C*r p*(|p.1|/|p.2|)^(ce^2) ∧
      |partialU G (partialV G (weightedScalar r φ ce)) p| ≤
        B*(Real.sqrt (r p)*(|p.1|/|p.2|)^(ce^2)+|p.1|^δ/Real.sqrt (r p)) := by
    have hp0 := hG0 hp
    have hu1 := hAbsU p hp
    have hpH : |p.1|^δ ≤ 1 := Real.rpow_le_one (abs_nonneg _) hu1 hδ
    let X := |p.1|/|p.2|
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
    have hw := rr63aC1_weightedWave (c := ce) (LocRi191.gtContU_solution_two hs) hG0 hp hlt hRpos
    have hout := clippedWaveMajorant hRpos (hrU.trans hu1) hX (by positivity) hpH
      hC.le (show 0 ≤ E by dsimp [E]; positivity) (show 0 ≤ C+1 by positivity)
      (hs.2.2.2.2.2.1 p hp).le hΩb (by simpa only [mul_assoc] using hF) hf hru hrv hw
    refine ⟨hF,?_⟩
    change _ ≤ B*(Real.sqrt (r p)*X^(ce^2)+|p.1|^δ/Real.sqrt (r p))
    apply hout.trans
    have hleft : 0 ≤ Real.sqrt (r p)*X^(ce^2) := by positivity
    have hright : 0 ≤ |p.1|^δ/Real.sqrt (r p) := by positivity
    dsimp only [B]
    nlinarith only [mul_nonneg (show 0 ≤ E*(C+1) by positivity) hleft,
      mul_nonneg (show 0 ≤ 128*C+|Λ| *E*C by positivity) hright]
  have hWave (p : ℝ × ℝ) (hp : p ∈ G) (hlt : p.1 < p.2) :=
    (hWaveRows p hp hlt).2
  have hForce (p : ℝ × ℝ) (hp : p ∈ G) :
      |scalarForcing G r ce p| ≤ 256*C*r p*(|p.1|/|p.2|)^(ce^2) := by
    rcases eq_or_lt_of_le (hG0 hp).1 with hEq | hLt
    · have hr0 : r p = 0 := (hd.1 p hp).2.mpr hEq
      have hg0 : radius p = 0 := by simp [radius,hEq]
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hV,_,hU,_⟩ := HE p hp
      have hV0 : partialV G r p-1/2 = 0 := by
        have h : |partialV G r p-1/2| ≤ 0 := by simpa [hEq] using hV
        exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
      have hU0 : partialU G r p+1/2 = 0 := by
        have h : |partialU G r p+1/2| ≤ 0 := by simpa [hEq] using hU
        exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
      simp only [scalarForcing,hr0,hg0,sub_self,mul_zero,zero_div,hU0,hV0,
        neg_zero,zero_mul,add_zero,abs_zero,le_refl]
    · exact (hWaveRows p hp hLt).1
  have hOut (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialU G (weightedScalar r φ ce) p| ≤ BOut*Real.sqrt (r p)*|p.1|^δ := by
    have hp0 := hG0 hp
    have hPos : 0 ≤ r p := (hd.1 p hp).1
    have hSeg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
      ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
    have hClose (t : ℝ) (ht : t ∈ Ioo p.1 p.2) : (p.1,t) ∈ closure (interior G) :=
      weightedRegionClosure hIn hseam hΛ hce hp (ht.1.trans ht.2) (hSeg t ⟨ht.1.le,ht.2.le⟩)
    have hF : ContDiffOn ℝ 2 f G := (hs.2.2.2.2.1.of_le (by norm_num)).sub
      (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
    have hZero (q : ℝ × ℝ) (hq : q ∈ G) (hzr : r q = 0) : f q = 0 := by
      have heq : q.1 = q.2 := (hd.1 q hq).2.mp hzr
      have hqeq : q = (q.1,q.1) := Prod.ext rfl heq.symm
      have hq' : (q.1,q.1) ∈ G := by rwa [← hqeq]
      rw [hqeq]
      dsimp only [f]
      rw [(hd.2 _ hq' rfl).2.1,(garfExact_centre ce q.1 ((hG0 hq').2)).2.2.2.1]
      simp [phiCenterLog,ce]
    have hCe1 : ce^2 < 1 := hShift.2.2.2.2.1.trans_lt hc1
    have hRaws (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
        (t-p.1)/4 ≤ r (p.1,t) ∧ r (p.1,t) ≤ 3*(t-p.1)/4 ∧
        |f (p.1,t)| ≤ T*|p.1|^δ*r (p.1,t) ∧ |partialU G r (p.1,t)| ≤ C+1 := by
      have htG := hSeg t ht
      obtain ⟨_,_,_,_,_,hRlo,hRhi,_⟩ := HE _ htG
      have hR := (hd.1 _ htG).1
      have hVal := (hValue _ htG).trans (mul_le_mul_of_nonneg_right (le_max_right B E)
        (show 0 ≤ r (p.1,t)*|p.1|^δ by positivity))
      refine ⟨hRlo,hRhi,?_,hrUall _ htG⟩
      calc
        _ ≤ T*(r (p.1,t)*|p.1|^δ) := hVal
        _ = _ := by ring
    have hfWave (t : ℝ) (ht : t ∈ Ioo p.1 p.2) :
        |partialU G (partialV G (fun q => Real.sqrt (r q)*f q)) (p.1,t)| ≤
          T*(Real.sqrt (r (p.1,t))*(|p.1|/|t|)^(ce^2)+|p.1|^δ/Real.sqrt (r (p.1,t))) :=
      (hWave _ (hSeg t ⟨ht.1.le,ht.2.le⟩) ht.1).trans
        (mul_le_mul_of_nonneg_right (le_max_left B E) (by positivity))
    have hEstimate := r63b4_outgoingWeightedTransport hp0.1 hp0.2 hCe1
      (show 0 ≤ |p.1|^δ by positivity) hT.le (show 0 ≤ C+1 by positivity)
      hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) hF hSeg hClose
      ((hd.1 _ (hSeg p.1 ⟨le_rfl,hp0.1⟩)).2.mpr rfl) hRaws hZero hfWave
    have hden : 1 ≤ 2*(n : ℝ)*(1-ce^2) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hh : 2*(n : ℝ)*(1-c^2) = 1 := by rw [hc]; field_simp; ring
      nlinarith only [hh,mul_le_mul_of_nonneg_right hShift.2.2.2.2.1 (show 0 ≤ 2*(n : ℝ) by positivity)]
    have hCoeff : 2*T/(1-ce^2) ≤ 4*(n : ℝ)*T := by
      apply (div_le_iff₀ (sub_pos.mpr hCe1)).2
      nlinarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ 2*T by positivity)]
    have hδ1 : δ ≤ 1 := by
      have ha : 3/4 < ce^2 := hShift.2.2.2.1
      dsimp [δ]
      nlinarith only [mul_le_mul (show 1-ce^2 ≤ 1/4 by linarith only [ha])
        (show 3+2*ce^2 ≤ 5 by linarith only [hd1]) (by positivity : 0 ≤ 3+2*ce^2)
        (by norm_num : (0:ℝ) ≤ 1/4)]
    have huPow : |p.1| ≤ |p.1|^δ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hp0.1.trans_lt hp0.2).ne) (hAbsU p hp) hδ1
    refine hEstimate.trans ?_
    calc
      _ ≤ (4*(n : ℝ)*T)*Real.sqrt (r p)*|p.1|^δ + 8*T*Real.sqrt (r p)*|p.1|^δ := by
        gcongr
      _ = _ := by dsimp only [BOut]; ring

  obtain ⟨D,hDB,hDG,hΩD,hrD,hφD,hDdata⟩ := HC c hc uIn huIn
    (huTail.trans (min_le_left _ _)) eps heps (heTail.trans_le (min_le_left _ _))
    hIn Ω r φ hs hd hcone
  have hdD : HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps := by
    rwa [hΩD,hrD,hφD]
  have hRadiusV (p : ℝ × ℝ) (hp : p ∈ G) : |partialV G r p| ≤ 3/4 := by
    obtain ⟨_,_,_,hvlo,hvhi,_⟩ := HE p hp
    change 1/4 ≤ partialV G r p at hvlo
    rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans hvlo)]
    exact hvhi
  have hRows (p : ℝ × ℝ) (hp : p ∈ G) :
      (p.2-p.1)/4 ≤ D.radiusEps p ∧ D.radiusEps p ≤ 3*(p.2-p.1)/4 ∧
      |partialV G D.radiusEps p| ≤ 3/4 ∧
      |D.phiEps p-phi ce p| ≤ T*|p.1|^δ*D.radiusEps p := by
    rw [hrD,hφD]
    obtain ⟨_,_,_,_,_,hRlo,hRhi,_⟩ := HE p hp
    refine ⟨hRlo,hRhi,hRadiusV p hp,(hValue p hp).trans ?_⟩
    calc
      _ ≤ T*(r p*|p.1|^δ) := mul_le_mul_of_nonneg_right (le_max_right B E)
        (show 0 ≤ r p*|p.1|^δ from mul_nonneg (hd.1 p hp).1 (by positivity))
      _ = _ := by ring
  have hWaveD (p : ℝ × ℝ) (hp : p ∈ G) (hlt : p.1 < p.2) :
      |partialU G (partialV G (weightedScalar D.radiusEps D.phiEps ce)) p| ≤
        T*(Real.sqrt (D.radiusEps p)*(|p.1|/|p.2|)^(ce^2)+|p.1|^δ/Real.sqrt (D.radiusEps p)) := by
    rw [hrD,hφD]
    exact (hWave p hp hlt).trans (mul_le_mul_of_nonneg_right (le_max_left B E) (by positivity))
  have hInc := HI c eps uIn hc heps (heTail.le.trans (min_le_right _ _)) huIn
    (huTail.trans (min_le_right _ _)) D hDB hDG hDdata hdD T hT.le hRows hWaveD
  rw [hrD,hφD] at hInc
  refine ⟨Ω,r,φ,hs,hd,hcone,?_⟩
  intro _ _ _ p hp
  let HU := |p.1|^δ
  let HV := |p.1| *(|p.1|/|p.2|)^(ce^2)+HU
  have hHU : 0 ≤ HU := by dsimp [HU]; positivity
  have hHV : 0 ≤ HV := by dsimp [HV,HU]; positivity
  have hJOut : |partialU G (weightedScalar r φ ce) p| ≤ J*Real.sqrt (r p)*HU :=
    (hOut p hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hHU)
  have hJIn : |partialV G (weightedScalar r φ ce) p| ≤ J*Real.sqrt (r p)*HV :=
    (hInc p hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hHV)
  have hBack := r63b4_scalarBackConversionOnRegion hs hd hG0 hE hM hJ p hp
    (hValue p hp) (hrUall p hp) ((hRadiusV p hp).trans (by linarith)) hJOut hJIn
  have hEA : E ≤ A := by dsimp only [A]; linarith
  have hBA : B ≤ A := by dsimp only [A]; linarith
  have hJA : J ≤ A := by dsimp only [A]; linarith
  have hFA : 256*C ≤ A := by dsimp only [A]; linarith
  have hBackA : J+(C+1)*E/2 ≤ A := by dsimp only [A]; linarith
  refine ⟨(hValue p hp).trans (mul_le_mul_of_nonneg_right hEA
    (mul_nonneg (hd.1 p hp).1 hHU)),?_,?_,?_,?_,?_,?_,hAbsU p hp,?_⟩
  · exact (hForce p hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFA (hd.1 p hp).1) (by positivity))
  · intro hlt
    exact (hWave p hp hlt).trans (mul_le_mul_of_nonneg_right hBA (by positivity))
  · exact hJOut.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJA (Real.sqrt_nonneg _)) hHU)
  · exact hJIn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJA (Real.sqrt_nonneg _)) hHV)
  · exact hBack.1.trans (mul_le_mul_of_nonneg_right hBackA hHU)
  · exact hBack.2.trans (mul_le_mul_of_nonneg_right hBackA hHV)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hΩb,_,_⟩ := HE p hp
    exact hΩb.trans (mul_le_mul_of_nonneg_right (by linarith only [hFA,hC]) (by positivity))

end CriticalCollapse.RrChainA
