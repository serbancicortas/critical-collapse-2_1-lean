module

public import CriticalCollapse.Proofs.RiiEps.StripQuantitativeSourceChain
public import CriticalCollapse.Proofs.RiiEps.StripJets
public import CriticalCollapse.Proofs.RiiEps.StripFullContract

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36

/-- Graph node STRIP2-G (STRIP2-CLOSE §§4.1–4.6), closed-strip transport
assembly. The full zeroth-order comparison and the transport data give
all G0–G4 estimates, both lapse rows and joint regularity in the actual
strip chart. The data coefficient A is fixed before the cone and strip. -/
theorem strip_g_from_closed_solution (n : ℕ) (A B K L : ℝ)
    (hn : 4 ≤ n) (hA : 0 ≤ A) (hB : 1 ≤ B) (hK : 1 ≤ K) :
    let a := 1-1/(2*(n : ℝ))
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ C ≥ B,
      ∀ T Umax W : ℝ, 0 < T → T < Umax → Umax ≤ U0 → 0 < W → W ≤ 1 →
      W^(n : ℝ) ≤ K*T^((a+2)/2) →
      ∀ (aE : ℝ) (Omega2 r phi : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 L (strip (-Umax) (-T) (-W)) Omega2 r phi →
      (∀ p ∈ strip (-Umax) (-T) (-W),
        let U := |p.1|
        let t := |p.2|
        let a := 1-1/(2*(n : ℝ))
        let D := strip (-Umax) (-T) (-W)
        let d := U^(a+2)+t^(2*(n : ℝ)-1)
        let ga := gammaApprox L aE (-T) (bondiGamma D Omega2 r) p
        d/B ≤ partialV D r p ∧ partialV D r p ≤ B*d ∧
        ga/B ≤ bondiGamma D Omega2 r p ∧ bondiGamma D Omega2 r p ≤ B*ga ∧
        U^a/(B*d) ≤ ga ∧ ga ≤ B*U^a/d ∧
        U^a/B ≤ Omega2 p ∧ Omega2 p ≤ B*U^a ∧
        |r p-U/2| ≤ B*U^(a+2) ∧ |partialU D r p+1/2| ≤ B*U^(a+1)) →
      (∀ t ∈ Icc 0 W,
        |Real.sqrt (r (-T,-t))*partialV (strip (-Umax) (-T) (-W)) phi (-T,-t)| ≤
          A*(T^(a+3/2)+t^((n : ℝ)-1))) →
      (∀ U ∈ Icc T Umax,
        |Real.sqrt (r (-U,-W))*partialU (strip (-Umax) (-T) (-W)) phi (-U,-W)| ≤
          A*U^(-(1/2) : ℝ)) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (fun p => Real.log (Omega2 p)) (-T,-t)| ≤
          A*(T^(a+1)+t^((n : ℝ)-1-n/(a+2)))) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) (-T,-t)| ≤
          A*(T^(2*a+2)+t^((n : ℝ)-2)*T^(-(1/2) : ℝ))) →
      (∀ t ∈ Icc 0 W,
        let D := strip (-Umax) (-T) (-W)
        |partialV D (partialV D (fun q => Real.log (Omega2 q))) (-T,-t)| ≤
          A*(T^(2*a+2)+t^((n : ℝ)-2-n/(a+2)))) →
      (∀ t ∈ Icc 0 W,
        let D := strip (-Umax) (-T) (-W)
        |partialV D (partialV D (partialV D phi)) (-T,-t)| ≤
          A*(T^(3*a+3)+t^((n : ℝ)-3)*T^(-(1/2):ℝ)+t^((n : ℝ)-2-n/(a+2))*T^(a+1))) →
      IsDoubleNullSolution 3 L (strip (-Umax) (-T) (-W)) Omega2 r phi ∧
        ContDiffOn ℝ 3 phi (strip (-Umax) (-T) (-W)) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Omega2 p)) (strip (-Umax) (-T) (-W)) ∧
        ContDiffOn ℝ 4 r (strip (-Umax) (-T) (-W)) ∧
        ∀ p ∈ strip (-Umax) (-T) (-W),
          let U := |p.1|
          let t := |p.2|
          let a := 1-1/(2*(n : ℝ))
          let D := strip (-Umax) (-T) (-W)
          let d := U^(a+2)+t^(2*(n : ℝ)-1)
          d/C ≤ partialV D r p ∧ partialV D r p ≤ C*d ∧
          U^a/(C*d) ≤ bondiGamma D Omega2 r p ∧
          bondiGamma D Omega2 r p ≤ C*U^a/d ∧
          U^a/C ≤ Omega2 p ∧ Omega2 p ≤ C*U^a ∧
          |derivWithin (fun w => phi (p.1,w)) (Icc (-W) 0) p.2| ≤
            C*(U^(a+1)+t^((n : ℝ)-1)*U^(-(1 : ℝ)/2)) ∧
          |derivWithin (fun w => Real.log (Omega2 (p.1,w))) (Icc (-W) 0) p.2| ≤
            C*(U^(a+1)+t^((n : ℝ)-1-(n : ℝ)/(a+2))) ∧
          |iteratedDerivWithin 2 (fun w => r (p.1,w)) (Icc (-W) 0) p.2| ≤
            C*(U^(2*a+3)+U^(a+2)*t^((n : ℝ)-1-(n : ℝ)/(a+2))+t^(2*(n : ℝ)-2)) ∧
          |iteratedDerivWithin 2 (fun w => phi (p.1,w)) (Icc (-W) 0) p.2| ≤
            C*(U^(2*a+2)+t^((n : ℝ)-2)*U^(-(1 : ℝ)/2)) ∧
          |iteratedDerivWithin 2 (fun w => Real.log (Omega2 (p.1,w))) (Icc (-W) 0) p.2| ≤
            C*(U^(2*a+2)+t^((n : ℝ)-2-(n : ℝ)/(a+2))) ∧
          |iteratedDerivWithin 3 (fun w => r (p.1,w)) (Icc (-W) 0) p.2| ≤
            C*(U^(3*a+4)+U^(a+2)*t^((n : ℝ)-2-(n : ℝ)/(a+2))+t^(2*(n : ℝ)-3)) ∧
          |iteratedDerivWithin 3 (fun w => phi (p.1,w)) (Icc (-W) 0) p.2| ≤
            C*(U^(3*a+3)+t^((n : ℝ)-3)*U^(-(1 : ℝ)/2)+
              t^((n : ℝ)-2-(n : ℝ)/(a+2))*U^(a+1)) ∧
          |partialU D phi p| ≤ C*U^(-(1 : ℝ)) := by
  intro a
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have ha : (2*(n : ℝ)-1)/(2*(n : ℝ)) = a := by
    dsimp only [a]
    field_simp
  have ha0 : 0 ≤ a := by
    dsimp only [a]
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨U1,hU1,hU11,M,hM,htransport⟩ := strip_quantitative_source_chain n A (2*B+1) K L
    hn hA (by positivity) hK
  dsimp only at htransport
  rw [ha] at htransport
  let U0 := min U1 (1/(8*B))
  let C := B+B^2+M
  have hBC : B ≤ C := by dsimp only [C]; linarith [sq_nonneg B]
  have hB2C : B^2 ≤ C := by dsimp only [C]; linarith
  have hMC : M ≤ C := by dsimp only [C]; linarith [sq_nonneg B]
  have hC0 : 0 < C := hB0.trans_le hBC
  refine ⟨U0,lt_min hU1 (by positivity),(min_le_left _ _).trans hU11,C,hBC,?_⟩
  intro T Umax W hT hTU hU hW hW1 hwidth aE Omega2 r phi hsol hz hDT hN hDTL hDTP hDTL2 hDT3
  let D := strip (-Umax) (-T) (-W)
  have hUb : Umax ≤ U1 := hU.trans (min_le_left _ _)
  have hUle : Umax ≤ 1 := hUb.trans hU11
  have hgeom (p : ℝ × ℝ) (hp : p ∈ D) :
      |p.1|/4 ≤ r p ∧ |r p| ≤ (2*B+1)*|p.1| ∧
      |partialV D r p| ≤ (2*B+1)*(|p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1)) ∧
      |partialU D r p| ≤ 2*B+1 ∧ Omega2 p ≤ (2*B+1)*|p.1|^a := by
    have hp0 : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hT)
    have hpU : 0 < |p.1| := abs_pos.mpr hp0.ne
    have hpUmax : |p.1| ≤ Umax := by rw [abs_of_neg hp0]; linarith [hp.1.1]
    have hpU1 := hpUmax.trans hUle
    have hsmall : B*|p.1| ≤ (1/8 : ℝ) := by
      have hle := hpUmax.trans (hU.trans (min_le_right U1 (1/(8*B))))
      have hmul := mul_le_mul_of_nonneg_left hle hB0.le
      rwa [show B*(1/(8*B)) = (1/8 : ℝ) by field_simp] at hmul
    obtain ⟨hrv0,hrv1,_,_,_,_,_,hO,hr,hru⟩ := hz p hp
    have hpow : |p.1|^(a+2) ≤ |p.1|^(2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hpU hpU1 (by linarith)
    have herr : |r p-|p.1|/2| ≤ |p.1|/8 := by
      apply hr.trans
      calc
        _ ≤ B*|p.1|^(2 : ℝ) := mul_le_mul_of_nonneg_left hpow hB0.le
        _ ≤ _ := by rw [Real.rpow_two]; nlinarith only [mul_le_mul_of_nonneg_right hsmall hpU.le]
    have hrd : 0 < |p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1) := by positivity
    have hrv : 0 < partialV D r p := (div_pos hrd hB0).trans_le hrv0
    have hpu : |p.1|^(a+1) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hpU hpU1
        (show 0 ≤ a+1 by linarith)
    have hlu : |partialU D r p+1/2| ≤ B := hru.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpu hB0.le)
    have hBM : B ≤ 2*B+1 := by linarith
    refine ⟨by linarith only [(abs_le.mp herr).1,hpU],?_,?_,?_,?_⟩
    · rw [abs_of_pos (by linarith only [(abs_le.mp herr).1,hpU] : 0 < r p)]
      nlinarith only [(abs_le.mp herr).2,hpU,mul_nonneg (show 0 ≤ 2*B by positivity) hpU.le]
    · rw [abs_of_pos hrv]
      exact hrv1.trans (mul_le_mul_of_nonneg_right hBM hrd.le)
    · exact abs_le.mpr ⟨by linarith only [(abs_le.mp hlu).1,hB],
        by linarith only [(abs_le.mp hlu).2,hB]⟩
    · exact hO.trans (mul_le_mul_of_nonneg_right hBM (by positivity))
  have hrows := htransport T Umax W hT hTU hUb hW hW1 hwidth Omega2 r phi hsol
    hgeom hDT hN hDTL hDTP hDTL2 hDT3
  have hphi : ContDiffOn ℝ 3 phi D := hsol.2.2.2.2.1
  have hlog : ContDiffOn ℝ 3 (fun p => Real.log (Omega2 p)) D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hr : ContDiffOn ℝ 4 r D := hsol.2.2.2.1
  have scale {x y : ℝ} (hx : |x| ≤ M*y) (hy : 0 ≤ y) : |x| ≤ C*y :=
    hx.trans (mul_le_mul_of_nonneg_right hMC hy)
  refine ⟨hsol,hphi,hlog,hr,?_⟩
  intro p hp
  have hT' : -Umax < -T := neg_lt_neg hTU
  have hw' : -W < 0 := neg_neg_of_pos hW
  have hpU : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hT)).ne
  let d := |p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1)
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨hr0,hr1,_,_,_,_,hO0,hO1,_,_⟩ := hz p hp
  have hrv : 0 < partialV D r p := (div_pos hd hB0).trans_le hr0
  have hgamma0 : |p.1|^a/(C*d) ≤ bondiGamma D Omega2 r p := by
    unfold bondiGamma
    apply (div_le_div_iff₀ (mul_pos hC0 hd) hrv).mpr
    have hb := (div_le_iff₀ hB0).mp hO0
    have hmul := mul_le_mul hr1 hb (by positivity) (by positivity)
    have hbound := mul_le_mul_of_nonneg_right hB2C
      (show 0 ≤ Omega2 p*d from mul_nonneg (hsol.2.2.2.2.2.1 p hp).le hd.le)
    change |p.1|^a * partialV D r p ≤ Omega2 p*(C*d)
    nlinarith only [hmul,hbound]
  have hgamma1 : bondiGamma D Omega2 r p ≤ C*|p.1|^a/d := by
    unfold bondiGamma
    apply (div_le_div_iff₀ hrv hd).mpr
    have hb := (div_le_iff₀ hB0).mp hr0
    have hmul := mul_le_mul hO1 hb (by positivity) (by positivity)
    have hbound := mul_le_mul_of_nonneg_right hB2C
      (show 0 ≤ |p.1|^a*partialV D r p by positivity)
    nlinarith only [hmul,hbound]
  obtain ⟨hP1,hPU,hL1,hR2,hP2,hL2,hR3,hP3⟩ := hrows p hp
  have jP := strip_outgoing_jets hT' hw' hp.1 hphi
  have jL := strip_outgoing_jets hT' hw' hp.1 hlog
  have jR := strip_outgoing_jets hT' hw' hp.1 (hr.of_le (by norm_num))
  have hpair : (p.1,p.2) = p := by cases p; rfl
  dsimp only
  change d/C ≤ _ ∧ _ ≤ C*d ∧ _
  refine ⟨(div_le_div_of_nonneg_left hd.le hB0 hBC).trans hr0,
    hr1.trans (mul_le_mul_of_nonneg_right hBC hd.le),hgamma0,hgamma1,
    (div_le_div_of_nonneg_left (by positivity) hB0 hBC).trans hO0,
    hO1.trans (mul_le_mul_of_nonneg_right hBC (by positivity)),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← iteratedDerivWithin_one, jP.1 _ hp.2,hpair,show (-(1 : ℝ))/2 = -(1/2) by ring]
    exact scale hP1 (by positivity)
  · rw [← iteratedDerivWithin_one, jL.1 _ hp.2,hpair]
    exact scale hL1 (by positivity)
  · rw [jR.2.1 _ hp.2,hpair]
    exact scale hR2 (by positivity)
  · rw [jP.2.1 _ hp.2,hpair,show (-(1 : ℝ))/2 = -(1/2) by ring]
    exact scale hP2 (by positivity)
  · rw [jL.2.1 _ hp.2,hpair]
    exact scale hL2 (by positivity)
  · rw [jR.2.2 _ hp.2,hpair]
    exact scale hR3 (by positivity)
  · rw [jP.2.2 _ hp.2,hpair,show (-(1 : ℝ))/2 = -(1/2) by ring]
    exact scale hP3 (by positivity)
  · exact scale hPU (by positivity)

end CriticalCollapse.RiiEps
