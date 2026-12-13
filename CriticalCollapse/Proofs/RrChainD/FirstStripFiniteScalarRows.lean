module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripScalarBounds
public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteApproximateInputs
public import CriticalCollapse.Proofs.RrChainD.FirstStripFinitePowerGradient
public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteTraceWeights
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set MeasureTheory Elem NCData EpsChainB RrChainC

/-- RR-64-B1 (B1-phi), RR64B-CLOSE §§4.1–4.2. The three scalar
rows follow on the raw power image from the finite matching data,
the outgoing energy and the radius rows on the same closed strip.
The approximate profile is constructed from the actual matching data. -/
theorem rr64b1_finitePowerScalarRows
    (n : ℕ) (c Λ A M : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*(n:ℝ)))
    (hΛ : Λ < 0) (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∃ U > 0, ∃ E₀ > 0, ∃ B > 0,
      ∀ eps ∈ Ioo (0:ℝ) E₀, ∀ uIn ∈ Ico (-U) 0,
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun V : ℝ => -(|V|/K)^(1/β)
      let S := firstStrip c Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let E := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let R := r ∘ w
      let Φ := φ ∘ w
      let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
        partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
      let φC := fun u => φ (u,vCurve d Λ u)
      let Φa := phiA d Λ θ φC ∘ w
      let g := partialV E (fun q => Φ q-Φa q)
      uIn < t → S ⊆ D → UniqueDiffOn ℝ S → IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ u ∈ Icc uIn t, let v := vCurve d Λ u
        0 < r (u,v) ∧ 1/4 ≤ partialV D r (u,v) ∧
        |partialU D φ (u,v)-(-d/u)*(1-Real.sqrt (v/u))| ≤
          A*|u|^(1-alphaC d+alphaC d/(2*d^2)) ∧
        |partialV D φ (u,v)-d/(|v|+Real.sqrt (u*v))| ≤ A*|u|^(1-alphaC d) ∧
        abs (θ v^2*partialV D r (u,v)-a/|v|) ≤ A*(|u|^β*|v|^(-1:ℝ))) →
      (∀ q ∈ E, |q.1|/4 ≤ R q ∧ R q ≤ |q.1| ∧
        |R q-|q.1|/2| ≤ M*|q.1|^(a+2) ∧ |partialU E R q| ≤ 1 ∧
        |partialV E R q| ≤ M*(|q.1|^(a+2)+|q.2|^(2*m-1))) →
      (∀ q ∈ E,
        (∫ V in VC q.1..q.2, (g (q.1,V))^2) +
        (∫ z in {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2},
          |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤ (1/2)*|q.1|^(RiiEps.energyOne m)) →
      ∀ q ∈ E,
        abs (partialU E Φ q-d/|q.1|) ≤ B*|q.1|^(1-alphaC d) ∧
        |partialV E Φ q| ≤ B*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)) ∧
        |partialU E (partialV E Φ) q| ≤
          B*(|q.2|^(m-1)*|q.1|^(-(3/2):ℝ)+|q.1|^a) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hc₁ : c^2 < 1 := by rw [hc]; exact sub_lt_self _ (by positivity)
  let T := 2*Real.sqrt (1+A)
  let L := 4*(1+A)
  obtain ⟨Uφ,hUφ,P,hP,Hφ⟩ := rr64b1_finiteApproximateInputs c Λ T L hc₁ hΛ (by positivity) (by positivity)
  obtain ⟨UC,hUC,HC⟩ := firstStrip_compactPastCover hΛ
  obtain ⟨EI,hEI,hEI₁,HI⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hn'
  obtain ⟨B,hB,HB⟩ := firstStripPower_scalarBounds_uniform c Λ A (1/2) (2*(n:ℝ)*P) M hc₁ hΛ
    hA (by norm_num) (by positivity) hM
  let U := min Uφ (min UC 1)
  refine ⟨U,lt_min hUφ (lt_min hUC one_pos),EI,hEI,B,hB,?_⟩
  intro eps he uIn hu D Ω r φ t d a b m β K VC uC S F E w R Φ θ φC Φa g hIn hSub hDiff hSol hData hR hEnergy
  have hS := Model2.isDoubleNullSolution_mono hSol hSub hDiff
  have huφ : uIn ∈ Ico (-Uφ) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huC : uIn ∈ Ico (-UC) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have hu₁ : -1 ≤ uIn := (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans hu.1
  have he₁ : eps ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.le.trans hEI₁⟩
  obtain ⟨ha,ha₁,_,hmn,_⟩ := HI c hc eps ⟨he.1.le,he.2.le⟩
  have ha₀ : 0 < d^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hd := sq_pos_iff.mp ha₀
  have hb := sub_pos.mpr ha₁
  have ht := uEps_neg he.1
  obtain ⟨_,hMeet,_,_,_,_⟩ := HC c eps he.1 ha uIn huC (vCurveEps c Λ eps t) le_rfl
  change regionIEps uIn t c Λ eps ∩ S = curveEps uIn t c Λ eps at hMeet
  have hMem (u : ℝ) (hu' : u ∈ Icc uIn t) :
      (u,vCurve d Λ u) ∈ regionIEps uIn t c Λ eps ∩ S := by
    rw [hMeet]
    exact ⟨hu'.1,hu'.2,congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps).symm u⟩
  have hDr := hSol.2.2.2.1.of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)
  have hAmbient (u : ℝ) (hu' : u ∈ Icc uIn t) :
      let p := (u,vCurve d Λ u)
      p ∈ D ∧ u ≤ p.2 ∧ 0 < r p ∧ 1/4 ≤ partialV D r p ∧
      |partialU D φ p-(-d/u)*(1-Real.sqrt (p.2/u))| ≤ A*|u|^(1-alphaC d+alphaC d/(2*d^2)) ∧
      |partialV D φ p-d/(|p.2|+Real.sqrt (u*p.2))| ≤ A*|u|^(1-alphaC d) ∧
      abs (θ p.2^2*partialV D r p-a/|p.2|) ≤ A*(|u|^β*|p.2|^(-1:ℝ)) := by
    have hz := hMem u hu'
    obtain ⟨hr,hν,hU,hV,hθ⟩ := hData u hu'
    exact And.intro (hSub hz.2) ⟨hz.1.2.2.1,hr,hν,hU,hV,hθ⟩
  obtain ⟨hθR,hφR,hθ,hφ⟩ := rr64b1_finiteTraceWeights hΛ ha₀ ha₁ hIn ht hu₁ hA
    hSol.2.1 hDr (hSol.2.2.2.2.1.of_le (by norm_num)) hAmbient
  obtain ⟨hPhys,hBounds⟩ := Hφ eps he₁ uIn huφ ha hIn hS.2.1 θ φC hθR hφR hθ hφ
  have hSolE := (firstStripPower_solution_iff hΛ he.1 hd ha₁ 3).mpr hS
  obtain ⟨hΦa,hGrad⟩ := rr64b1_finitePowerGradient hΛ he.1 hn' hP.le ha ha₁ hmn
    hS.2.1 (show E ⊆ E from Subset.rfl) hSolE.2.1 hPhys
    (fun p hp => ⟨(hBounds p hp).1,(hBounds p hp).2.1⟩)
  have hSol₂ : IsDoubleNullSolution 2 Λ S Ω r φ :=
    ⟨by norm_num,hS.2.1,hS.2.2.1.of_le (by norm_num),hS.2.2.2.1.of_le (by norm_num),
      hS.2.2.2.2.1.of_le (by norm_num),hS.2.2.2.2.2⟩
  have hTrace (u : ℝ) (hu' : u ∈ Icc uIn t) :
      let v := vCurveEps c Λ eps u
      r (u,v) ≤ |u| ∧
      |partialU S φ (u,v)-(d/|u|)*(1-Real.sqrt (v/u))| ≤ A*|u|^(1-a*(a+1)+(a+1)/2) ∧
      |partialV S φ (u,v)-d/(|v|+Real.sqrt (u*v))| ≤ A*|u|^(1-a*(a+1)) := by
    simp only [Eps290.vCurveEps_eq_vCurve]
    let p := (u,vCurve d Λ u)
    have hp := (hMem u hu').2
    have hpV := firstStrip_negativeOutgoing hΛ he.1 hd p hp
    have hInv : w (F p) = p := by
      dsimp only [w,F]
      rw [negativePowerChart_inverse hb.ne' hpV]
    have hRad : r p ≤ |u| := by
      have hh := (hR (F p) (mem_image_of_mem F hp)).2.1
      change r (w (F p)) ≤ |u| at hh
      rwa [hInv] at hh
    have hExp : alphaC d/(2*d^2) = (a+1)/2 := by
      change d^2*(d^2+1)/(2*d^2) = (a+1)/2
      field_simp [hd]
      rfl
    have hDifferentiable := hSol.2.2.2.2.1.differentiableOn (by norm_num) p (hSub hp)
    have hU := Model2.partialU_subset hSub hDiff hp hDifferentiable
    have hV := Model2.partialV_subset hSub hDiff hp hDifferentiable
    change partialU S φ (u,vCurve d Λ u) = partialU D φ (u,vCurve d Λ u) at hU
    change partialV S φ (u,vCurve d Λ u) = partialV D φ (u,vCurve d Λ u) at hV
    rw [show cEps c eps = d from rfl,hU,hV]
    refine ⟨hRad,?_,(hData u hu').2.2.2.1⟩
    have h := (hData u hu').2.2.1
    rw [hExp] at h
    simpa only [abs_of_neg (hu'.2.trans_lt ht),div_neg,neg_div,alphaC,a] using h
  have hVΦ := hSolE.2.2.2.2.1.differentiableOn (by norm_num)
  have hVΦa := hΦa.differentiableOn (by norm_num)
  have hFlux (q : ℝ × ℝ) (hq : q ∈ E) :
      (∫ V in negativePowerChart b (vCurveEps c Λ eps q.1)..q.2,
        (partialV E Φ (q.1,V)-partialV E Φa (q.1,V))^2) ≤ (1/2)*|q.1|^(RiiEps.energyOne m) := by
    have hShape : E = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t} :=
      firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
    have hq' := hShape ▸ hq
    have hPhi (V : ℝ) (hV : V ∈ Icc (VC q.1) q.2) :
        g (q.1,V) = partialV E Φ (q.1,V)-partialV E Φa (q.1,V) := by
      have hvE : (q.1,V) ∈ E := hShape.symm ▸ ⟨hq'.1,hq'.2.1,hV.1,hV.2.trans hq'.2.2.2⟩
      exact DoubleNull.partialV_sub (hSolE.2.1 _ hvE) (hVΦ _ hvE) (hVΦa _ hvE)
    have hVC : negativePowerChart b (vCurveEps c Λ eps q.1) = VC q.1 :=
      firstStripPower_matchingCurve hΛ hd q.1
    rw [hVC]
    have hEq := intervalIntegral.integral_congr (μ := volume) (a := VC q.1) (b := q.2)
      (fun V hV => congrArg (· ^ (2:ℕ)) (hPhi V (by rwa [uIcc_of_le hq'.2.2.1] at hV)).symm)
    rw [hEq]
    have hNonneg : 0 ≤ ∫ z in
        {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2},
        |z.1|⁻¹*(g z)^2 ∂(volume.prod volume) :=
      integral_nonneg (fun _ => by positivity)
    exact (le_add_of_nonneg_right hNonneg).trans (hEnergy q hq)
  exact HB eps ⟨he.1.le,he₁.2⟩ ha uIn t hu₁ hIn ht Ω r φ hSol₂ hTrace hR Φa
    (DoubleNull.contDiffOn_partialV (n := 1) hΦa hSolE.2.1).continuousOn
    (fun q hq => by
      change |partialV E Φa q| ≤ (2*(n:ℝ)*P)*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ))
      have hh : |partialV E Φa q| ≤ (2*(n:ℝ)*P)*(|q.1|^(-(1/2):ℝ)*|q.2|^(m-1)) := (hGrad q hq).2
      rwa [mul_comm (|q.2|^(m-1))])
    hFlux

end CriticalCollapse.RrChainD
