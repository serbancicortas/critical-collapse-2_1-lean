module

public import CriticalCollapse.Proofs.Prio7.ImprovedScalarEnergy
public import CriticalCollapse.Proofs.Prio7.ImprovedScalarConeTrace
public import CriticalCollapse.Proofs.Prio7.ImprovedScalarTransport
public import CriticalCollapse.Proofs.Ria279.FifthMixedAlgebra

@[expose] public section
namespace CriticalCollapse.Prio7
open Set Filter Topology MeasureTheory DoubleNull CentreExt NCData Elem Ri211 Ria279
open RrChainA Rrx294 GarfExact Rij276 GammaCe MiscBGB
open scoped Topology

private theorem regionIEps_closureInterior {uIn a c Λ eps : ℝ} (hu : uIn < a)
    (ha : a < 0) (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (htop : a < vCurveEps c Λ eps a) :
    let G := regionIEps uIn a c Λ eps
    G ⊆ closure (interior G) := by
  intro G
  let K := curveCoeffEps c Λ eps
  let d := (cEps c eps)^2
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have heq : G = regionK d K uIn ∩ {q | q.1 ≤ a} := by
    ext q
    change (uIn ≤ q.1 ∧ q.1 ≤ a ∧ q.1 ≤ q.2 ∧ q.2 ≤ vCurveEps c Λ eps q.1) ↔
      (uIn ≤ q.1 ∧ q.1 < 0 ∧ q.1 ≤ q.2 ∧ q.2 ≤ -(K*|q.1|^(d+2))) ∧ q.1 ≤ a
    rw [rrP_curveFormula hc]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans_lt ha,h.2.2.1,h.2.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2.1,h.1.2.2.2⟩⟩
  have hConv : Convex ℝ G := by
    rw [heq]
    exact (Riasm275.MetricBridge.convex_region (sq_nonneg _) hK.le).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ a)
  let g := vCurveEps c Λ eps
  have hCont : Continuous g := by
    rw [show g = fun u => -(K*|u|^(d+2)) from funext (rrP_curveFormula hc)]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (show 0 ≤ d+2 by dsimp [d]; positivity)))).neg
  let t := (a+g a)/2
  have ht1 : a < t := by dsimp [t,g]; linarith only [htop]
  have ht2 : t < g a := by dsimp [t,g]; linarith only [htop]
  have hNear : {w : ℝ | w < t ∧ t < g w} ∈ 𝓝 a :=
    ((isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt continuous_const hCont)).mem_nhds ⟨ht1,ht2⟩
  have hcl : a ∈ closure (Ioo uIn a) := by
    rw [closure_Ioo hu.ne]
    exact ⟨hu.le,le_rfl⟩
  have : NeBot (nhdsWithin a (Ioo uIn a)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hh : ∀ᶠ w in nhdsWithin a (Ioo uIn a),
      w < t ∧ t < g w ∧ w ∈ Ioo uIn a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hNear,eventually_mem_nhdsWithin] with w hw hw'
    exact ⟨hw.1,hw.2,hw'⟩
  obtain ⟨w,hwt,htg,hw⟩ := hh.exists
  let O : Set (ℝ × ℝ) := {q | uIn < q.1 ∧ q.1 < a ∧ q.1 < q.2 ∧ q.2 < g q.1}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd (hCont.comp continuous_fst))))
  have hsub : O ⊆ G := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  have hN : (interior G).Nonempty := ⟨(w,t),hO.subset_interior_iff.mpr hsub ⟨hw.1,hw.2,hwt,htg⟩⟩
  exact fun _ hq => GT03.mem_closure_interior_of_convex hConv hN hq

private theorem secondScalarValueAt {G : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u v d P : ℝ} (huv : u ≤ v) (hv : v < 0) (hd : 3/4 ≤ d)
    (hG : UniqueDiffOn ℝ G) (hf : ContDiffOn ℝ 2 f G) (hP : 0 ≤ P)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ G) (hz : f (u,u) = 0)
    (hR : ∀ t ∈ Icc u v, 0 ≤ r (u,t) ∧ r (u,t) ≤ r (u,v))
    (hV : ∀ t ∈ Icc u v, |partialV G f (u,t)| ≤ P*(r (u,t))^2*(|u|^(d-1/2)*|t|^(-d-1/2))) :
    |f (u,v)| ≤ (4*P)*(r (u,v))^2*(|u|^(d-1/2)*|v|^(-d-1/2))*|v| := by
  have hi := Energy2.integral_partialV_segment hG (hf.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hi
  have hc := ((contDiffOn_partialV (n := 1) hf hG).continuousOn.comp (by fun_prop) hseg).abs
  have hI := c2phiE_Z_integral huv hv hd
  have hh := intervalIntegral.integral_mono_on huv
    (hc.intervalIntegrable_of_Icc (μ := volume) huv)
    (hI.1.const_mul (P*(r (u,v))^2)) (by
      intro t ht
      exact (hV t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hR t ht).1 (hR t ht).2 2) hP)
        (by positivity)))
  rw [intervalIntegral.integral_const_mul] at hh
  calc
    _ ≤ ∫ t in u..v, |partialV G f (u,t)| := by
      rw [← hi]
      exact intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ _ := hh.trans ((mul_le_mul_of_nonneg_left hI.2 (by positivity)).trans_eq (by ring))

/-- R63B-4 K4a–K4c (RR-63B-STEPS §5.2). The clipped energy and all
improved scalar value and first derivative rows, including both minima
and the mixed derivative, hold on one prescribed Region I development. -/
theorem r63b4_constructedImprovedScalarRows {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ Q > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      (∀ p ∈ G,
        let r := D.radiusEps
        let X := (|p.1|/|p.2|)^(ce^2)
        (p.2-p.1)/4 ≤ r p ∧ 0 ≤ partialV G r p ∧ partialU G r p ≤ 0 ∧
        r p ≤ |p.1| ∧ (r p)^2*X ≤ 1 ∧ Q⁻¹*X ≤ D.OmegaEpsSq p ∧ D.OmegaEpsSq p ≤ Q*X) ∧
      ∀ p ∈ G,
        let r := D.radiusEps
        let f := fun q => D.phiEps q-phi ce q
        let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
        |scalarForcing G r ce p| ≤ Q*(r p)^2*Z ∧
        clippedEnergy7 G f p.1 p.2 a ≤ Q*improvedWeight (ce^2) r p ∧
        |f p| ≤ Q*min ((r p)^3*Z) ((r p)^2*Z*|p.2|) ∧
        |partialU G f p| ≤ Q*min ((r p)^2*Z) (r p*Z*|p.2|) ∧
        |partialV G f p| ≤ Q*(r p)^2*Z ∧
        |partialU G (partialV G f) p| ≤ Q*r p*Z := by
  obtain ⟨B,hB,U₀,hU₀,e₀,he₀,heCap,H₀⟩ := r63b4_constructedImprovedScalarEnergy hn hΛ
  obtain ⟨J,hJ,U₁,hU₁,e₁,he₁,he16,H₁⟩ := r63b4_improvedWeightedScalarConeTrace hn hΛ
  obtain ⟨U₂,hU₂,e₂,he₂,_,H₂⟩ := r63b4_clippedScalarCentreJets hn hΛ
  let U := min U₀ (min U₁ (min U₂ (1/2)))
  let e := min e₀ (min e₁ e₂)
  let A := 7*B+8*|Λ| *B^2
  let P := 4*A+J+B
  let S := 4*P
  let Q := 6*B+4*A+2*P+2*S
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQB : B ≤ Q := by dsimp only [Q]; linarith only [hA,hP,hS,hB]
  have hQP : P ≤ Q := by dsimp only [Q]; linarith only [hA,hP,hS,hB]
  have hQS : S ≤ Q := by dsimp only [Q]; linarith only [hA,hP,hS,hB]
  have hQU : 4*A+S ≤ Q := by dsimp only [Q]; linarith only [hP,hS,hB]
  have hQm : 4*B+(3/2)*P ≤ Q := by dsimp only [Q]; linarith only [hA,hP,hS,hB]
  refine ⟨Q,hQ,U,lt_min hU₀ (lt_min hU₁ (lt_min hU₂ (by norm_num))),
    e,lt_min he₀ (lt_min he₁ he₂),(min_le_left _ _).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hU₁' := huAbs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU₂' := huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε := he.2.trans_le (min_le_left _ _)
  have he₁' := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he₂' := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have heps1 := he.2.trans_le (min_le_right e (eps1 uIn))
  have hu1 : -1 < uIn := by
    have hh := huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [abs_of_neg hu.2] at hh
    linarith only [hh]
  have hIn := ((bn01_between_iff hu.2 hu1 he.1).2 heps1).1
  have ha := uEps_neg he.1
  have he16' := he₁'.le.trans he16
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hd₀ : 3/4 ≤ ce^2 := (rrP_parameterShifts hc₀ hc₁ he.1.le he16').2.2.2.1.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hd₀])
  obtain ⟨D,hDB,hDE,hdB,hd,hCone,H⟩ := H₀ c hc uIn
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩ eps
    ⟨he.1,lt_min (hε.trans_le (min_le_left _ _)) heps1⟩
  change D.domainEps = G at hDE
  let r := D.radiusEps
  let f := fun q => D.phiEps q-phi ce q
  let w := weightedScalar r D.phiEps ce
  have hCenter (t : ℝ) (ht : (t,t) ∈ G) : r (t,t) = 0 ∧ f (t,t) = 0 := by
    have hr₀ : r (t,t) = 0 := (hd.1 _ ht).2.mpr rfl
    have hf₀ : |f (t,t)| ≤ B*(r (t,t))^3*(|t|^(ce^2-1/2)*|t|^(-ce^2-1/2)) :=
      (H _ ht).2.2.2.1
    rw [hr₀] at hf₀
    exact ⟨hr₀,abs_nonpos_iff.mp (by simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),
      mul_zero,zero_mul] using hf₀)⟩
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq r D.phiEps := by
    rw [← hDE]; exact D.solutionEps
  have hs₂ := LocRi191.gtContU_solution_two hs
  have hG0 : G ⊆ D0 := r63b3srcClipped_epsD07 hΛ ha
  have hClose := regionIEps_closureInterior hIn ha hΛ hce D.hab
  have hr : ContDiffOn ℝ 2 r G := hs.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 2 f G := (hs.2.2.2.2.1.of_le (by norm_num)).sub
    (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
  have hJets := H₂ c hc uIn hu.2 hU₂' eps he.1 he₂' hIn D.OmegaEpsSq r D.phiEps hs hd
  have hbPast := (r63b3_regionIEps_compactPast (uIn := uIn) (c := c) (Λ := Λ)
    (eps := eps) ha).2
  have hPast (p : ℝ × ℝ) (hp : p ∈ G) : clippedDelta7 p.1 p.2 a ⊆ G :=
    r63b3srcClipped_epsContainment7 ha hp
  have hrv (q : ℝ × ℝ) (hq : q ∈ G) : |partialV G r q| ≤ 3/4 :=
    abs_le.mpr ⟨by linarith only [(H q hq).1.2.1],(H q hq).1.2.2.1⟩
  have hru (q : ℝ × ℝ) (hq : q ∈ G) : |partialU G r q| ≤ 3/4 :=
    abs_le.mpr ⟨(H q hq).1.2.2.2.1,by linarith only [(H q hq).1.2.2.2.2.1]⟩
  have hMon (p : ℝ × ℝ) (hp : p ∈ G) :
      ∀ q ∈ clippedDelta7 p.1 p.2 a, r q ≤ r p :=
    r63b3srcClipped_radiusMonotone7 hp.2.1 hs.2.1 (hr.of_le (by norm_num)) (hPast p hp)
      (fun q hq => (H q (hPast p hp hq)).1.2.2.2.2.1.trans (by norm_num))
      (fun q hq => (by norm_num : (0:ℝ) ≤ 1/4).trans (H q (hPast p hp hq)).1.2.1)
  have hTrace (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialV G w (min p.2 a,p.2)| ≤ J*(r p)^2*Real.sqrt (r p)*
        (|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) := by
    by_cases h : a < p.2
    · have ht := H₁ c eps uIn (epsilonSeam c Λ eps) hc he.1 he₁'.le hu.2 hU₁'
        D hDB hdB (by rw [hDE]; exact hG0) p hp h (hbPast.1 hp).2.2.2 (r p) (H p hp).1.1
      rw [hDE] at ht
      simpa only [w,min_eq_right h.le] using ht.trans_eq (by ring)
    · rw [min_eq_left (le_of_not_gt h)]
      have hzG : (p.2,p.2) ∈ G := hPast p hp ⟨(hG0 hp).1,le_min le_rfl (le_of_not_gt h),le_rfl⟩
      obtain ⟨hzR,hzF⟩ := hCenter p.2 hzG
      change |partialV G (fun q => Real.sqrt (r q)*f q) (p.2,p.2)| ≤ _
      rw [sqrtProduct_partialV hs.2.1 (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
        hzG (fun _ => hzF),hzR,hzF]
      simp only [Real.sqrt_zero,zero_mul,mul_zero,zero_div,add_zero,abs_zero]
      positivity [(hd.1 p hp).1]
  have hFirst (p : ℝ × ℝ) (hp : p ∈ G) :
      let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
      |partialU G f p| ≤ P*(r p)^2*Z ∧ |partialV G f p| ≤ P*(r p)^2*Z ∧
      |partialU G w p| ≤ 4*A*r p*Real.sqrt (r p)*Z*|p.2| := by
    intro Z
    by_cases hlt : p.1 < p.2
    · have hdiag : (p.1,p.1) ∈ G :=
        hPast p hp ⟨le_rfl,le_min le_rfl hp.2.1,hlt.le⟩
      have h0 := r63b4_improvedScalarTransport (r := r) (f := f) (a := a)
        (d := ce^2) (C := B) (A := A) (J := J)
        hlt hp.2.1 (hG0 hp).2 hd₀ hB.le hA hs.2.1 hr hf (hPast p hp)
        (fun t ht => hClose (hPast p hp ⟨le_rfl,le_min ht.1.le hp.2.1,ht.2.le⟩))
        (fun q hq => ⟨(H q (hPast p hp hq)).1.1,hMon p hp q hq⟩)
        (fun q hq => hru q (hPast p hp hq)) (fun q hq => hrv q (hPast p hp hq))
        (fun q hq => (H q (hPast p hp hq)).2.2.2.1)
        (hCenter _ hdiag).1
        (fun q hq hqLt => (H q (hPast p hp hq)).2.2.2.2 hqLt) (hTrace p hp)
      refine ⟨h0.1.trans ?_,h0.2.1,h0.2.2⟩
      gcongr
      dsimp only [P]
      linarith only [hJ]
    · have heq := le_antisymm (hG0 hp).1 (le_of_not_gt hlt)
      have ep : p = (p.1,p.1) := Prod.ext rfl heq.symm
      have hdiag : (p.1,p.1) ∈ G := ep ▸ hp
      obtain ⟨hr0,hf0⟩ := hCenter p.1 hdiag
      have hzW : partialU G w (p.1,p.1) = 0 := by
        change partialU G (fun q => Real.sqrt (r q)*f q) (p.1,p.1) = 0
        rw [sqrtProduct_partialU hs.2.1 (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
          hdiag (fun _ => hf0),hr0,hf0]
        simp
      have hu0 : partialU G f p = 0 := by rw [ep]; exact (hJets _ hdiag).1
      have hv0 : partialV G f p = 0 := by rw [ep]; exact (hJets _ hdiag).2.1
      have hw0 : partialU G w p = 0 := by rwa [ep]
      rw [hu0,hv0,hw0,abs_zero]
      refine ⟨?_,?_,?_⟩ <;> dsimp [Z] <;> positivity [(hd.1 p hp).1]
  refine ⟨D,hDB,hDE,hdB,hd,hCone,?_,?_⟩
  · intro p hp r' X
    obtain ⟨hgap,hv,_,_,hu',hrU,hsmall,hΩlo,hΩhi⟩ := (H p hp).1
    have hX : 0 ≤ X := by dsimp [X]; positivity
    exact ⟨hgap,by linarith only [hv],by linarith only [hu'],hrU,hsmall,
      (mul_le_mul_of_nonneg_right (inv_anti₀ hB hQB) hX).trans hΩlo,
      hΩhi.trans (mul_le_mul_of_nonneg_right hQB hX)⟩
  intro p hp r' f' Z
  have huv := (hG0 hp).1
  have hrP := (hd.1 p hp).1
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ clippedDelta7 p.1 p.2 a :=
    ⟨le_rfl,le_min ht.1 hp.2.1,ht.2⟩
  have hzF : f (p.1,p.1) = 0 := (hCenter _ (hPast p hp (hseg p.1 ⟨le_rfl,huv⟩))).2
  have hVal₂ : |f p| ≤ S*(r p)^2*Z*|p.2| :=
    secondScalarValueAt huv (hG0 hp).2 hd₀ hs.2.1 hf hP
      (fun t ht => hPast p hp (hseg t ht)) hzF
      (fun t ht => ⟨(hd.1 _ (hPast p hp (hseg t ht))).1,hMon p hp _ (hseg t ht)⟩)
      (fun t ht => (hFirst _ (hPast p hp (hseg t ht))).2.1)
  have hU₂b : |partialU G f p| ≤ (4*A+S)*r p*Z*|p.2| := by
    by_cases hlt : p.1 < p.2
    · have hrPos : 0 < r p := lt_of_le_of_ne hrP (fun h => hlt.ne ((hd.1 p hp).2.mp h.symm))
      have hWP := sqrtProduct_partialU hs.2.1 (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
        hp (fun h => (hrPos.ne' h).elim)
      have hValB : |f p| ≤ 2*S*r p*(r p*Z*|p.2|) :=
        hVal₂.trans (by nlinarith only [show 0 ≤ S*(r p)^2*Z*|p.2| by positivity])
      have hWPB : |partialU G w p| ≤ Real.sqrt (r p)*(4*A*(r p*Z*|p.2|)) :=
        (hFirst p hp).2.2.trans_eq (by ring)
      exact (weighted_to_scalar_bound (Real.sqrt_pos.mpr hrPos) (Real.sq_sqrt hrP)
        hS (by positivity) (hru p hp) hValB hWP hWPB).trans_eq (by ring)
    · have ep : p = (p.1,p.1) := Prod.ext rfl (le_antisymm huv (le_of_not_gt hlt)).symm
      have hdiag : (p.1,p.1) ∈ G := ep ▸ hp
      rw [show partialU G f p = 0 by rw [ep]; exact (hJets _ hdiag).1,abs_zero]
      positivity
  have hMix : |partialU G (partialV G f) p| ≤ (4*B+(3/2)*P)*r p*Z := by
    by_cases hlt : p.1 < p.2
    · have hrPos : 0 < r p := lt_of_le_of_ne hrP (fun h => hlt.ne ((hd.1 p hp).2.mp h.symm))
      exact c2phiE_mixed_of_first hrPos hB.le hP hZ (rr63aC1_differenceWave hs₂ hG0 hp hlt)
        ((H p hp).2.1.trans (by gcongr; linarith only [hB]))
        (hFirst p hp).1 (hFirst p hp).2.1 (hru p hp) (hrv p hp)
    · have ep : p = (p.1,p.1) := Prod.ext rfl (le_antisymm huv (le_of_not_gt hlt)).symm
      have hdiag : (p.1,p.1) ∈ G := ep ▸ hp
      have hComm := partialUV_comm_withinAt hs.2.1 hdiag (hf _ hdiag) (hClose hdiag)
      rw [show partialU G (partialV G f) p = 0 by rw [ep,hComm]; exact (hJets _ hdiag).2.2.1,abs_zero]
      positivity
  change |scalarForcing G r ce p| ≤ Q*(r p)^2*Z ∧
    clippedEnergy7 G f p.1 p.2 a ≤ Q*improvedWeight (ce^2) r p ∧
    |f p| ≤ Q*min ((r p)^3*Z) ((r p)^2*Z*|p.2|) ∧
    |partialU G f p| ≤ Q*min ((r p)^2*Z) (r p*Z*|p.2|) ∧
    |partialV G f p| ≤ Q*(r p)^2*Z ∧
    |partialU G (partialV G f) p| ≤ Q*r p*Z
  have hPow₂ : 0 ≤ (r p)^2*Z := by positivity
  have hScaleB := mul_le_mul_of_nonneg_right hQB hPow₂
  have hScaleP := mul_le_mul_of_nonneg_right hQP hPow₂
  refine ⟨((H p hp).2.1).trans (by simpa only [mul_assoc] using hScaleB),
    ((H p hp).2.2.1).trans (mul_le_mul_of_nonneg_right hQB (by unfold improvedWeight; positivity)),
    ?_,?_,(hFirst p hp).2.1.trans (by simpa only [mul_assoc] using hScaleP),
    hMix.trans (by gcongr)⟩
  · rw [mul_min_of_nonneg _ _ hQ.le]
    have h₁ := mul_le_mul_of_nonneg_right hQB (show 0 ≤ (r p)^3*Z by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hQS (show 0 ≤ (r p)^2*Z*|p.2| by positivity)
    exact le_min ((H p hp).2.2.2.1.trans (by simpa only [mul_assoc] using h₁))
      (hVal₂.trans (by simpa only [mul_assoc] using h₂))
  · rw [mul_min_of_nonneg _ _ hQ.le]
    have h := mul_le_mul_of_nonneg_right hQU (show 0 ≤ r p*Z*|p.2| by positivity)
    exact le_min ((hFirst p hp).1.trans (by simpa only [mul_assoc] using hScaleP))
      (hU₂b.trans (by simpa only [mul_assoc] using h))

end CriticalCollapse.Prio7
