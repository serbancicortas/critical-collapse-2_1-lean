module

public import CriticalCollapse.Proofs.RrChainC.MatchingCurveRightSource

@[expose] public section
namespace CriticalCollapse.RrChainC

open Filter Set Elem NCData GammaCe Rrx294 RrChainB
open scoped Topology

/-- RR-F1-T2 (RR-F1-DOWNSTREAM, T2). Radius, scalar and the
anomaly-subtracted logarithmic lapse have three right matching-curve
traces in the power chart and their exact conversions in the
normalized chart. -/
theorem rrF1T2_rightMatchingFields {c Λ eps uIn s m : ℝ}
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0) (hm : 0 < m)
    (hs : s ∈ Icc uIn (uEps eps)) (hSeam : vCurveEps c Λ eps s = uEps eps)
    (hD : D.domainEps = regionIEps uIn (uEps eps) c Λ eps) :
    let a := uEps eps
    let b := epsilonSeam c Λ eps
    let g := vCurveEps c Λ eps
    let Q := fun v : ℝ => -|v|^(1/(2*m))
    let v := outgoingPowerInverse m
    let V := Q ∘ g
    let I := Icc (Q a) (Q b)
    let J := fun u => Icc (Q a) (V u)
    let H := fun t => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,t))
    let E := fun t => if Q a < t then H (v t) else H (v (Q a))
    let F := renormalizedV E (Q b)
    let K := fun u => Icc (F (Q a)) (F (V u))
    let l := 𝓝[Ioc s a] s
    let O := fun u t => Real.log ((2*m*|t|^(2*m-1)*D.OmegaEpsSq (u,v t))*Real.exp (-E t))
    let R := fun u t => D.radiusEps (u,v t)
    let P := fun u t => D.phiEps (u,v t)
    let M := fun u t => Real.log (1+|t|^m*|u|^(-1/2:ℝ))
    ∀ L : ℝ → ℝ → ℝ, (L = O ∨ L = R ∨ L = P ∨ L = M) →
      ∃ d₁ d₂ d₃ : ℝ,
        let h₁ := derivWithin E I (Q a)
        let h₂ := iteratedDerivWithin 2 E I (Q a)
        let Lhat := fun u => L u ∘ Function.invFunOn F (J u)
        Tendsto (fun u => derivWithin (L u) (J u) (V u)) l (𝓝 d₁) ∧
        Tendsto (fun u => iteratedDerivWithin 2 (L u) (J u) (V u)) l (𝓝 d₂) ∧
        Tendsto (fun u => iteratedDerivWithin 3 (L u) (J u) (V u)) l (𝓝 d₃) ∧
        Tendsto (fun u => derivWithin (Lhat u) (K u) (F (V u))) l
          (𝓝 (Real.exp (-E (Q a))*d₁)) ∧
        Tendsto (fun u => iteratedDerivWithin 2 (Lhat u) (K u) (F (V u))) l
          (𝓝 (Real.exp (-2*E (Q a))*(d₂-h₁*d₁))) ∧
        Tendsto (fun u => iteratedDerivWithin 3 (Lhat u) (K u) (F (V u))) l
          (𝓝 (Real.exp (-3*E (Q a))*(d₃-3*h₁*d₂+(2*h₁^2-h₂)*d₁))) := by
  intro a b g Q v V I J H E F K l O R P M L hL
  change g s = a at hSeam
  let G := regionIEps uIn a c Λ eps
  have hSol : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hD
    rw [← hD]
    exact D.solutionEps
  have ha := uEps_neg he
  have hb : b < 0 := vCurveEps_neg c Λ eps a hΛ hc ha
  have hQb : Q b < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hMol (u : ℝ) (hu : u ∈ Ioc s a) : a < g u ∧ g u ≤ b := by
    have hMono := rr64bW_curveStrictMono hΛ hc
    exact ⟨hSeam ▸ hMono (hs.2.trans ha.le) (hu.2.trans ha.le) hu.1,
      hMono.monotoneOn (hu.2.trans ha.le) ha.le hu.2⟩
  have hFibre (u : ℝ) (hu : u ∈ Ioc s a) (t : ℝ) (ht : t ∈ J u) : t < 0 ∧ (u,v t) ∈ G := by
    obtain ⟨_,hb'⟩ := hMol u hu
    have hgu : g u < 0 := hb'.trans_lt hb
    have hVb : V u ≤ Q b := by
      change -|g u|^(1/(2*m)) ≤ -|b|^(1/(2*m))
      rw [abs_of_neg hgu,abs_of_neg hb]
      exact neg_le_neg (Real.rpow_le_rpow (neg_nonneg.mpr hb.le) (neg_le_neg hb') (by positivity))
    have ht0 := (ht.2.trans hVb).trans_lt hQb
    have hQa : Q a < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)
    have hInvA : v (Q a) = a := rrF1ChDef_powerInverse_left hm ha
    have hInvV : v (V u) = g u := rrF1ChDef_powerInverse_left hm hgu
    have hMono := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
    have hlo : a ≤ v t := by
      rw [← hInvA]
      exact hMono hQa ht0 ht.1
    have hhi : v t ≤ g u := by
      rw [← hInvV]
      exact hMono ht0 (hVb.trans_lt hQb) ht.2
    exact ⟨ht0,hs.1.trans hu.1.le,hu.2,hu.2.trans hlo,hhi⟩
  have trace (f : ℝ × ℝ → ℝ) (B : ℝ → ℝ) (hf : ContDiffOn ℝ 3 f G) (hB : ContDiffOn ℝ 3 B I)
      (hEq : ∀ u ∈ Ioc s a, EqOn (L u) (fun t => f (u,v t)+B t) (J u)) :=
    rrF1T2_rightSourceTrace D hΛ he hc hm hs hSeam hD f B L hf hB hEq
  rcases hL with rfl | rfl | rfl | rfl
  · let A := fun t : ℝ => 2*m*|t|^(2*m-1)
    let B := fun t => Real.log (A t)-E t
    have hApos (t : ℝ) (ht : t < 0) : 0 < A t :=
      mul_pos (mul_pos (by norm_num) hm) (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
    have hAbs : ContDiffOn ℝ 3 (fun t : ℝ => |t|^(2*m-1)) I := by
      apply ((contDiffOn_id.neg : ContDiffOn ℝ 3 (fun t : ℝ => -t) I).rpow_const_of_ne (p := 2*m-1)
        (fun t ht => neg_ne_zero.mpr (ht.2.trans_lt hQb).ne)).congr
      intro t ht
      exact congrArg (fun x : ℝ => x^(2*m-1)) (abs_of_neg (ht.2.trans_lt hQb))
    have hE : ContDiffOn ℝ 3 E I := (rrF1T2_matchingConePowerAnomaly D hb hm).1
    have hB : ContDiffOn ℝ 3 B I :=
      ((contDiffOn_const.mul hAbs).log (fun t ht => (hApos t (ht.2.trans_lt hQb)).ne')).sub hE
    have hΩ := hSol.2.2.2.2.2.1
    have hlog := hSol.2.2.1.log (fun p hp => (hΩ p hp).ne')
    have hEq (u : ℝ) (hu : u ∈ Ioc s a) : EqOn (O u)
        (fun t => Real.log (D.OmegaEpsSq (u,v t))+B t) (J u) := by
      intro t ht
      obtain ⟨ht0,hp⟩ := hFibre u hu t ht
      change Real.log ((A t*D.OmegaEpsSq (u,v t))*Real.exp (-E t)) =
        Real.log (D.OmegaEpsSq (u,v t)) + (Real.log (A t)-E t)
      rw [(rrF1ChDef_lapse (P := 1) (H := E t) (mul_pos (hApos t ht0) (hΩ _ hp))).1,
        Real.log_mul (hApos t ht0).ne' (hΩ _ hp).ne']
      ring
    exact ⟨_,_,_,trace _ B hlog hB hEq⟩
  · exact ⟨_,_,_,trace D.radiusEps (fun _ => 0)
      (hSol.2.2.2.1.of_le (by norm_num)) contDiffOn_const (fun _ _ _ _ => (add_zero _).symm)⟩
  · exact ⟨_,_,_,trace D.phiEps (fun _ => 0)
      hSol.2.2.2.2.1 contDiffOn_const (fun _ _ _ _ => (add_zero _).symm)⟩

  · let f := fun p : ℝ × ℝ => Real.log (1+|p.2|^(1/2:ℝ)*|p.1|^(-1/2:ℝ))
    have hNeg₁ p (hp : p ∈ G) : p.1 < 0 := hp.2.1.trans_lt ha
    have hNeg₂ p (hp : p ∈ G) : p.2 < 0 :=
      hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hc (hNeg₁ p hp))
    have hP₁ : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => |p.1|^(-1/2:ℝ)) G := by
      apply (contDiffOn_fst.neg.rpow_const_of_ne (p := (-1/2:ℝ)) (s := G)
        (fun p hp => neg_ne_zero.mpr (hNeg₁ p hp).ne)).congr
      intro p hp
      rw [abs_of_neg (hNeg₁ p hp)]
    have hP₂ : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => |p.2|^(1/2:ℝ)) G := by
      apply (contDiffOn_snd.neg.rpow_const_of_ne (p := (1/2:ℝ)) (s := G)
        (fun p hp => neg_ne_zero.mpr (hNeg₂ p hp).ne)).congr
      intro p hp
      rw [abs_of_neg (hNeg₂ p hp)]
    have hf : ContDiffOn ℝ 3 f G :=
      (contDiffOn_const.add (hP₂.mul hP₁)).log (fun p _ => by positivity)
    have hEq (u : ℝ) (hu : u ∈ Ioc s a) : EqOn (M u)
        (fun t => f (u,v t)+0) (J u) := by
      intro t ht
      have ht₀ := (hFibre u hu t ht).1
      have hv : |v t| = |t|^(2*m) := by
        change |-(-t)^(2*m)| = |t|^(2*m)
        rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht₀.le) _),abs_of_neg ht₀]
      change Real.log (1+|t|^m*|u|^(-1/2:ℝ)) =
        Real.log (1+|v t|^(1/2:ℝ)*|u|^(-1/2:ℝ))+0
      rw [add_zero,hv,← Real.rpow_mul (abs_nonneg t),show 2*m*(1/2:ℝ) = m by ring]
    exact ⟨_,_,_,trace f (fun _ => 0) hf contDiffOn_const hEq⟩

end CriticalCollapse.RrChainC
