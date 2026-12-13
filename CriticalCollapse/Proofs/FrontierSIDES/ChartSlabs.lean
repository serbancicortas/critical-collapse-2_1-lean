module

public import CriticalCollapse.Proofs.FrontierW74.MatchingAmbientSlab
public import CriticalCollapse.Proofs.FrontierW74.PrescribedSideSolution
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.FrontierSIDES

open Set Elem NCData Rrx294 RrChainB RrChainC GammaCe EpsChainB Geom FrontierW74

/-- RR-F1-DOWNSTREAM §3.4, the anomaly in the original power label,
clipped to its seam value below the seam. -/
noncomputable def conePowerAnomaly {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (m V : ℝ) : ℝ :=
  let A := -|a|^(1/(2*m))
  let H := fun t => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,t))
  if A < V then H (outgoingPowerInverse m V) else H (outgoingPowerInverse m A)

/-- Graph node RR-64-B2-SIDES (RR-F1-DOWNSTREAM §3.1). The negative
power coordinate preserves the outgoing order. -/
theorem negativePowerLabel_strictMono {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (fun v : ℝ => -|v|^(1/(2*m))) (Iio 0) := by
  intro x hx y hy hxy
  change -|x|^(1/(2*m)) < -|y|^(1/(2*m))
  rw [abs_of_neg hx,abs_of_neg hy]
  exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) (by positivity))

/-- Graph node RR-64-B2-SIDES (RR-F1-DOWNSTREAM §3.4). The clipped
anomaly yields an increasing integral chart on the whole interval. -/
theorem rr64b2Sides_coneChartOrder {a b eps Λ m z : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m)
    (hz : z ≤ -|a|^(1/(2*m))) :
    let Q := fun v : ℝ => -|v|^(1/(2*m))
    let E := conePowerAnomaly D m
    let F := renormalizedV E (Q b)
    let J := Icc z (Q b)
    ContinuousOn E J ∧ ContinuousOn F J ∧ StrictMonoOn F J := by
  intro Q E F J
  have hAB : Q a < Q b := negativePowerLabel_strictMono hm (D.hab.trans hb) hb D.hab
  have hELeft : ContinuousOn E (Icc z (Q a)) :=
    continuousOn_const.congr fun _ hx => ite_eq_right (not_lt_of_ge hx.2)
  have hERight : ContinuousOn E (Icc (Q a) (Q b)) :=
    (rrF1T2_matchingConePowerAnomaly D hb hm).1.continuousOn
  have hE : ContinuousOn E J := by
    dsimp only [J]
    rw [← Icc_union_Icc_eq_Icc hz hAB.le]
    exact hELeft.union_of_isClosed hERight isClosed_Icc isClosed_Icc
  have hDer (V : ℝ) (hV : V ∈ J) : HasDerivWithinAt F (Real.exp (E V)) J V :=
    rrF1ChDef_hasDerivWithinAt hE hV
  have hCont : ContinuousOn F J := fun V hV => (hDer V hV).continuousWithinAt
  refine ⟨hE,hCont, strictMonoOn_of_deriv_pos (convex_Icc z (Q b)) hCont ?_⟩
  intro V hV
  have hV' : V ∈ Ioo z (Q b) := by simpa only [J,interior_Icc] using hV
  rw [(hDer V (interior_subset hV)).hasDerivAt (Icc_mem_nhds hV'.1 hV'.2) |>.deriv]
  exact Real.exp_pos _

/-- Graph node RR-64-B2-SIDES (RR-F1-DOWNSTREAM §3.4). The validation of
the corrected chart on one closed side uses the corresponding smooth
restriction of the power anomaly. -/
theorem rr64b2Sides_coneAnomalyOnFibre {a b eps Λ m l h : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m)
    (hTop : h ≤ -|b|^(1/(2*m)))
    (hSide : h ≤ -|a|^(1/(2*m)) ∨ -|a|^(1/(2*m)) ≤ l) :
    ContDiffOn ℝ 3 (conePowerAnomaly D m) (Icc l h) := by
  rcases hSide with hLeft | hRight
  · exact contDiffOn_const.congr fun _ hx => ite_eq_right (not_lt_of_ge (hx.2.trans hLeft))
  · exact (rrF1T2_matchingConePowerAnomaly D hb hm).1.mono (Icc_subset_Icc hRight hTop)

/-- Graph node RR-64-B2-SIDES (RR-F1-DOWNSTREAM §3.4). On the Region I
matching interval the anomaly-corrected logarithmic lapse is classical. -/
theorem rr64b2Sides_lapseFibreSmooth {G : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ} {E : ℝ → ℝ}
    {b l v m : ℝ} (hlv : l < v) (hv : v < 0) (hm : 0 < m)
    (hG : UniqueDiffOn ℝ G) (hΩ : ContDiffOn ℝ 3 Ω G)
    (hPos : ∀ p ∈ G, 0 < Ω p) (hFibre : ∀ w ∈ Icc l v, (b,w) ∈ G) :
    let Q := fun w : ℝ => -|w|^(1/(2*m))
    let J := Icc (Q l) (Q v)
    ContDiffOn ℝ 3 E J →
    ContDiffOn ℝ 3
      (fun x => Real.log ((2*m*|x|^(2*m-1)*Ω (b,outgoingPowerInverse m x))*Real.exp (-E x))) J := by
  intro Q J hE
  have hV : Q v < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hNeg : J ⊆ Iio 0 := fun _ hx => hx.2.trans_lt hV
  have hPower : ContDiffOn ℝ 3 (fun x : ℝ => |x|^(2*m-1)) J := by
    have hS : ContDiffOn ℝ 3 (fun x : ℝ => (-x)^(2*m-1)) J := by
      apply contDiffOn_id.neg.rpow_const_of_ne
      exact fun x hx => (neg_pos.mpr (hNeg hx)).ne'
    exact hS.congr fun x hx => by rw [abs_of_neg (hNeg hx)]
  have hMap (x : ℝ) (hx : x ∈ J) : (b,outgoingPowerInverse m x) ∈ G := by
    apply hFibre
    have hL := (negativePowerLabel_strictMono hm) (hlv.trans hv) hv hlv
    have hMono := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
    exact ⟨rrF1ChDef_powerInverse_left hm (hlv.trans hv) ▸ hMono (hL.trans hV) (hNeg hx) hx.1,
      rrF1ChDef_powerInverse_left hm hv ▸ hMono (hNeg hx) hV hx.2⟩
  have hs := (rr64A_physicalChartJets hlv hv hm hG hΩ hFibre).2.1
  apply (((contDiffOn_const.mul hPower).mul hs).mul
    (Real.contDiff_exp.contDiffOn.comp hE.neg (mapsTo_univ _ _))).log
  intro x hx
  have hΩ₀ := hPos _ (hMap x hx)
  have hx₀ := (hNeg hx : x < 0)
  exact (mul_pos (mul_pos (mul_pos (by positivity : 0 < 2*m)
    (Real.rpow_pos_of_pos (abs_pos.mpr hx₀.ne) _)) hΩ₀) (Real.exp_pos _)).ne'

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §2). The smooth ambient side
slab uses the same inverse interval as the corrected first strip.
The exact evaluations are valid on the full closed slab. -/
theorem rr64b2Sides_ambientChartSlab {uIn a b l h eps Λ m z : ℝ}
    (C : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m)
    (hu : uIn < a) (hlh : l < h) (hah : a ≤ h) (hhb : h ≤ b)
    (hz : z ≤ -|a|^(1/(2*m))) (hzl : z ≤ -|l|^(1/(2*m)))
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hCover : kM uIn a b ⊆ D)
    (hSide : h ≤ a ∨ a ≤ l) :
    let q := 1/(2*m)
    let Q := fun v : ℝ => -|v|^q
    let E := conePowerAnomaly C m
    let F := renormalizedV E (Q b)
    let J := Icc z (Q b)
    let S := kM uIn a b ∩ (Prod.snd ⁻¹' Icc l h)
    let w := fun p : ℝ × ℝ => (p.1,outgoingPowerInverse m (Function.invFunOn F J p.2))
    let chart := fun p : ℝ × ℝ => (p.1,F (Q p.2))
    let T := chart '' S
    let Ωhat := fun p => Ω (w p)/(q*(-(w p).2)^(q-1)*Real.exp (E (Function.invFunOn F J p.2)))
    IsDoubleNullSolution 3 Λ T Ωhat (r ∘ w) (φ ∘ w) ∧
    ∀ p ∈ S, w (chart p) = p ∧
      Ωhat (chart p) = (2*m*|Q p.2|^(2*m-1)*Ω p)*Real.exp (-E (Q p.2)) := by
  intro q Q E F J S w chart T Ωhat
  obtain ⟨hLocal,hEval⟩ := rr64b2Sides_mixedSlabSolution C hb hm hu hlh hah hhb hSol hCover hSide
  let I := Icc (Q l) (Q h)
  let w₀ := fun p : ℝ × ℝ => (p.1,outgoingPowerInverse m (Function.invFunOn F I p.2))
  let Ω₀ := fun p => Ω (w₀ p)/(q*(-(w₀ p).2)^(q-1)*Real.exp (E (Function.invFunOn F I p.2)))
  change IsDoubleNullSolution 3 Λ T Ω₀ (r ∘ w₀) (φ ∘ w₀) at hLocal
  have hh := hhb.trans_lt hb
  have hl := hlh.trans hh
  have hQ := (negativePowerLabel_strictMono hm).monotoneOn
  have hIJ : I ⊆ J := Icc_subset_Icc hzl (hQ hh hb hhb)
  have hFM := (rr64b2Sides_coneChartOrder C hb hm hz).2.2
  have hIn (p : ℝ × ℝ) (hp : p ∈ S) : Q p.2 ∈ I :=
    ⟨hQ hl (hp.2.2.trans_lt hh) hp.2.1,hQ (hp.2.2.trans_lt hh) hh hp.2.2⟩
  have hInv : EqOn (Function.invFunOn F J) (Function.invFunOn F I) (Prod.snd '' T) := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    change Function.invFunOn F J (F (Q p.2)) = Function.invFunOn F I (F (Q p.2))
    rw [hFM.injOn.leftInvOn_invFunOn (hIJ (hIn p hp)),
      (hFM.injOn.mono hIJ).leftInvOn_invFunOn (hIn p hp)]
  have hW : EqOn w w₀ T := fun _ hp =>
    Prod.ext rfl (congrArg (outgoingPowerInverse m) (hInv (mem_image_of_mem Prod.snd hp)))
  have hΩ : EqOn Ωhat Ω₀ T := by
    intro p hp
    dsimp only [Ωhat,Ω₀]
    rw [hW hp,hInv (mem_image_of_mem _ hp)]
  refine ⟨GarfProv.solution_congr hΩ (fun _ hp => congrArg r (hW hp))
    (fun _ hp => congrArg φ (hW hp)) hLocal,?_⟩
  intro p hp
  have hT : chart p ∈ T := mem_image_of_mem chart hp
  rw [hW hT,hΩ hT]
  exact hEval p hp

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §3.3). Interior points of
the first strip accumulate at every point of the closed strip, also
in the physical label. -/
theorem rr64b2Sides_physicalInterior {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1) :
    firstStrip c Λ uIn eps ⊆ closure (interior (firstStrip c Λ uIn eps)) := by
  let t := uEps eps
  let d := cEps c eps
  let b := 1-d^2
  let S := firstStrip c Λ uIn eps
  let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
  let T := F '' S
  let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
  have hce := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have ht := uEps_neg he
  have hb : 0 < b := sub_pos.mpr ha₁
  have hNeg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 :=
    hp.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hce ht)
  have hRange : MapsTo Prod.snd T (Iio 0) := by
    rintro _ ⟨p,hp,rfl⟩
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr (hNeg p hp)) _)
  have hT : T ⊆ closure (interior T) := by
    obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha₀ ha₁
    have hβ := (Riid288.curveC_exponents ha₀ ha₁).2.1
    have hβ₁ : 2-alphaC d ≤ 1 := by
      change 2-d^2*(d^2+1) ≤ 1
      nlinarith only [ha₀,sq_nonneg (d^2-(3/4:ℝ))]
    have hEq : T = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧
      -((curveCoeffEps c Λ eps)^b*|p.1|^(2-alphaC d)) ≤ p.2 ∧
      p.2 ≤ -((curveCoeffEps c Λ eps)^b*|t|^(2-alphaC d))} :=
      firstStripPower_eq_realFirstStrip hΛ hce ha₁ ht
    rw [hEq]
    exact (realFirstStrip_calculus hIn ht hK hβ hβ₁).2.2.2
  have hST : w '' T = S := by
    ext p
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      simpa only [w,F,negativePowerChart_inverse hb.ne' (hNeg q hq),Prod.eta] using hq
    · intro hp
      exact ⟨F p,mem_image_of_mem F hp,Prod.ext rfl (negativePowerChart_inverse hb.ne' (hNeg p hp))⟩
  have hDiffeo := negativePowerChart_diffeomorphism (inv_pos.mpr hb) 1
  have hCl := rr64b2Sides_closureInteriorInOutgoingChart hT hRange
    hDiffeo.contDiffOn.continuousOn hDiffeo.strictMonoOn
  change w '' T ⊆ closure (interior (w '' T)) at hCl
  rwa [hST] at hCl

end CriticalCollapse.FrontierSIDES
