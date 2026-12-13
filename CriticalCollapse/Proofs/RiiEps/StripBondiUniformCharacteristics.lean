module

public import CriticalCollapse.Proofs.RiiEps.StripBondiCharacteristicJets

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2 GammaCe Elem Rrx294

/-- RIIE2-M (L.2653–2728). The closed characteristic argument has
one uniform cutoff. The actual source endpoint is assumed ordered,
as supplied by the explicit eps1 bound, and every other cutoff is
chosen before the incoming cone. -/
theorem strip_bondi_from_uniform_characteristics (n : ℕ) (hn : 4 ≤ n)
    (L eta : ℝ) (hL : L < 0) (heta : 0 < eta) (A Mdisp : ℝ) (hA : 0 ≤ A) (hEtaSmall : eta < 2-alphaC (b0c n)) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ M > 0,
    ∃ epsStar > 0, epsStar ≤ 1/16 ∧ ∀ uIn ∈ Ico (-U0) 0,
    ∀ eps V0 : ℝ,
    ∀ (D : NonCollapsingInteriorData (sourceConeCutoff eps) eps L)
      (Edata : NonCollapsingExteriorData D (epsilonSeam (b0c n) L eps)
        (epsilonVSeam n (b0c n) L eps) V0),
    ∀ Omega2 r phi : ℝ × ℝ → ℝ,
    0 < eps → eps ≤ epsStar → 0 ≤ V0 → uIn < sourceConeCutoff eps →
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 L S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog (b0c n)) D.OmegaSq D.radius D.phi →
    (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
      Edata.radius (sourceConeCutoff eps,V) = D.radius (Eiib299.chartW n (sourceConeCutoff eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
      Edata.OmegaSq (sourceConeCutoff eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (sourceConeCutoff eps,V))) →
    let gammaB := fun V => Edata.OmegaSq (sourceConeCutoff eps,V)/
      partialV Edata.domain Edata.radius (sourceConeCutoff eps,V)
    let uEnd := sourceConeCutoff eps
    let wEnd := sourceRenormalizedCoordinate n eps gammaB (sourceStripEndpoint n L eps)
    let aE := ((1-eps)*b0c n)^2
    let a := 1-1/(2*(n : ℝ))
    let T := -uEnd
    let Umax := -uIn
    let VEnd := sourceStripEndpoint n L eps
    let w := sourceRenormalizedCoordinate n eps gammaB
    let J := fun V => (2*|uEnd|^((b0c n)^2)/gammaB V)^(eps*(2-eps))
    let Q := strip uIn uEnd VEnd
    ∀ Oold rold : ℝ × ℝ → ℝ,
    DifferentiableOn ℝ rold Q →
    (∀ V ∈ Icc VEnd 0, rold (uEnd,V) = Edata.radius (uEnd,V)) →
    (∀ V ∈ Icc VEnd 0, Oold (uEnd,V) = Edata.OmegaEpsSq (uEnd,V)) →
    (∀ p ∈ Q, r (p.1,w p.2) = rold p) →
    (∀ p ∈ Q, Omega2 (p.1,w p.2) = Oold p/J p.2) →
    IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi →
    let P := strip uIn uEnd wEnd
    (∀ p ∈ Q,
      let d := |p.1|^(aE+2)+|p.2|^((2*(n : ℝ)-1)*(1-eps)^2)
      let g := bondiGamma Q Oold rold
      let R := partialV Q rold
      |(|p.1|^aE/g p)-(|p.1|^aE/gammaApprox L aE uEnd g p)| ≤
        Mdisp*d*|p.1|^(2-alphaC (b0c n)-eta) ∧
      |R p-radiusVApprox L aE uEnd g R p| ≤ Mdisp*d*|p.1|^(2-alphaC (b0c n)-eta)) →
    (∀ u ∈ Icc uIn uEnd,
      |r (u,wEnd)-|u|/2| ≤ A*|u|^(a+2) ∧
      |partialU P r (u,wEnd)+1/2| ≤ A*|u|^(a+1)) →
    (∀ U ∈ Icc T Umax,
      |Real.sqrt (r (-U,wEnd))*partialU (strip uIn uEnd wEnd) phi (-U,wEnd)| ≤
        A*U^(-(1/2) : ℝ)) →
    let I := Icc (epsilonVSeam n (b0c n) L eps) V0
    let out := RrChainC.outgoingDerivative eps ((b0c n)^2) |uEnd| gammaB I
    let F := fun V => Edata.phiEps (uEnd,V)
    let G := fun V => Real.log (Edata.OmegaEpsSq (uEnd,V)/J V)
    (∀ V ∈ Icc VEnd 0, phi (uEnd,w V) = F V) →
    (∀ V ∈ Icc VEnd 0, let t := |w V|
      |Real.sqrt (Edata.radiusEps (uEnd,V))*out F V| ≤ A*(T^(a+3/2)+t^((n : ℝ)-1)) ∧
      |out G V| ≤ A*(T^(a+1)+t^((n : ℝ)-1-(n : ℝ)/(a+2))) ∧
      |(out^[2] F) V| ≤ A*(T^(2*a+2)+t^((n : ℝ)-2)*T^(-(1/2):ℝ)) ∧
      |(out^[2] G) V| ≤ A*(T^(2*a+2)+t^((n : ℝ)-2-(n : ℝ)/(a+2))) ∧
      |(out^[3] F) V| ≤ A*(T^(3*a+3)+t^((n : ℝ)-3)*T^(-(1/2):ℝ)+
        t^((n : ℝ)-2-(n : ℝ)/(a+2))*T^(a+1))) →
    let D := strip uIn uEnd wEnd
    let inv := Function.invFunOn (bondiMap r) D
    let Phi := phi ∘ inv
    let gamma := bondiGamma D Omega2 r ∘ inv
    let bar := bondiGammabar D r ∘ inv
    let N := partialU D phi ∘ inv
    ∀ p ∈ D, let J := fixedUSlice (bondiMap r '' D) p.1
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun rho => gamma (p.1,rho)) J (r p)| ≤
          M*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun rho => bar (p.1,rho)) J (r p)| ≤
          M*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
      |bar (p.1,r p)| ≤ M ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun rho => Phi (p.1,rho)) J (r p)| ≤
          M*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun rho => N (p.1,rho)) J (r p)| ≤
          M*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
      |N (p.1,r p)| ≤ M*|p.1|^(-(1 : ℝ)) := by
  obtain ⟨UW,hUW,K,hK,htransportWidth⟩ := strip_transport_width_from_data n hn L hL
  obtain ⟨UG,hUG,hUG1,Cbg,hCbg,hEwidth,hEwidth16,hwidth⟩ :=
    source_width_from_characteristic_data n hn L hL
  obtain ⟨UA,hUA,_,B,hB,happrox⟩ := strip_source_approximate_weights n hn L hL
  obtain ⟨UL,hUL,_,hlog⟩ :=
    strip_source_log_bounds_from_dispersion n hn L eta Mdisp hL hEtaSmall
  obtain ⟨UR,hUR,_,hpositive⟩ := strip_radius_lower_from_incoming_estimate A hA
  let R := A+2*B*(1+K^2)
  let F := 4*B^2
  let Qc := A+|L| * F*(R+1)/2
  let B' := max (2*B) (max F (max R Qc))
  have hB2 : B ≤ 2*B := by linarith
  have hB' : 1 ≤ B' := hB.trans (hB2.trans (le_max_left _ _))
  obtain ⟨UM,hUM,hUM1,M,hM,hest⟩ :=
    strip_bondi_from_closed_solution n A B' K L eta hn hL heta hA hB' hK
  let U0 := min UG (min UW (min UA (min UL (min UR UM))))
  have hU0G : U0 ≤ UG := min_le_left _ _
  have hRest : U0 ≤ min UW (min UA (min UL (min UR UM))) := min_le_right _ _
  have hU0W : U0 ≤ UW := hRest.trans (min_le_left _ _)
  have hRest' := hRest.trans (min_le_right UW (min UA (min UL (min UR UM))))
  have hU0A : U0 ≤ UA := hRest'.trans (min_le_left _ _)
  have hRest'' := hRest'.trans (min_le_right UA (min UL (min UR UM)))
  have hU0L : U0 ≤ UL := hRest''.trans (min_le_left _ _)
  have hLast := hRest''.trans (min_le_right UL (min UR UM))
  have hU0R : U0 ≤ UR := hLast.trans (min_le_left _ _)
  have hU0M : U0 ≤ UM := hLast.trans (min_le_right _ _)
  let k := Real.log 2/(n : ℝ)
  let H := max 1 (|L|^2)
  let Ewidth := min (min (1/16 : ℝ) (k^3/(27*(4*Cbg*H+1)))) (k^3/(27*(H+1)))
  refine ⟨U0,lt_min hUG (lt_min hUW (lt_min hUA (lt_min hUL (lt_min hUR hUM)))),
    hU0G.trans hUG1,M,hM,Ewidth,hEwidth,hEwidth16,?_⟩
  intro uIn huIn eps V0 D E O r phi he he16' hV0 hu S hsol hcenter hdR hdO
    gammaB uEnd wEnd aE a T Umax VEnd w J Q Oold rold hrold hR0 hO0 hR hO
    hnew P hdisp hN hNu I out Fcone G hPhi hData
  have he16 : eps ≤ 1/16 := he16'.trans hEwidth16
  have carrier (V : ℝ) (hV : U0 ≤ V) : uIn ∈ Ico (-V) 0 :=
    ⟨(neg_le_neg hV).trans huIn.1,huIn.2⟩
  have huM : -uIn ≤ UM := (neg_le.mp huIn.1).trans hU0M
  have huR : |uIn| ≤ UR := by
    rw [abs_of_neg huIn.2]
    exact (neg_le.mp huIn.1).trans hU0R
  have huEnd : uIn ≤ uEnd := hu.le
  have huNeg : uEnd < 0 := uEps_neg he
  let W := -wEnd
  have wEndNeg := (hwidth uIn (carrier UG hU0G) eps he he16' hu.le V0 hV0 D E
    hsol hcenter hdR hdO).2.2.1
  have wEndSmall := (hwidth uIn (carrier UG hU0G) eps he he16' hu.le V0 hV0 D E
    hsol hcenter hdR hdO).2.2.2.1
  change wEnd < 0 at wEndNeg
  change |wEnd| ≤ eps^2 at wEndSmall
  have hW1 : W ≤ 1 := by
    rw [abs_of_neg wEndNeg] at wEndSmall
    change -wEnd ≤ 1
    have he1 : eps ≤ 1 := by linarith
    nlinarith only [wEndSmall,he1,mul_nonneg he.le (sub_nonneg.mpr he1)]
  have hWp := htransportWidth uIn (carrier UW hU0W) eps he he16 hu.le V0 hV0 D E
    hsol hcenter hdR hdO
  have hc : (b0c n)^2 = a := b0Par_c_sq n hn
  change |wEnd|^(n : ℝ) ≤ K*|uEnd|^(((b0c n)^2+2)/2) at hWp
  have hwidthPower : W^(n : ℝ) ≤ K*T^((a+2)/2) := by
    rw [abs_of_neg wEndNeg,abs_of_neg huNeg,hc] at hWp
    exact hWp
  have hEnd : epsilonVSeam n (b0c n) L eps = VEnd := by
    simp only [VEnd,epsilonVSeam,epsilonSeam,Eps290.vCurveEps_eq_vCurve,
      NCData.cEps,sourceStripEndpoint,sourceConeCutoff,uEps]
  have hVC := (RrChainA.rrP_actualVSeamUnit D E he).1
  have hT : |uEnd| = T := abs_of_neg (uEps_neg he)
  have hrTrace (V : ℝ) (hV : V ∈ Icc VEnd 0) :
      r (uEnd,w V) = E.radiusEps (uEnd,V) := by
    rw [hR (uEnd,V) ⟨⟨huEnd,le_rfl⟩,hV⟩, hR0 V hV]
    exact (E.radius_data V ⟨hEnd.trans_le hV.1,hV.2.trans hV0⟩).symm
  have hOTrace (V : ℝ) (hV : V ∈ Icc VEnd 0) :
      O (uEnd,w V) = E.OmegaEpsSq (uEnd,V)/J V := by
    rw [hO (uEnd,V) ⟨⟨huEnd,le_rfl⟩,hV⟩,hO0 V hV]
  have hwEq (V : ℝ) :
      tildeV eps ((b0c n)^2) |uEnd|
        (fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)) V = w V := rfl
  have hterminal :=
    strip_weighted_terminal_bounds (a := (b0c n)^2) (m := (n : ℝ)) (A := A)
      huEnd hVC hV0 E
  have hterminal' :=
    hterminal O r phi (by simpa only [hEnd, hwEq] using hnew)
      (by simpa only [hEnd, hwEq] using hrTrace)
      (by simpa only [hEnd, hwEq] using hPhi)
      (by simpa only [hEnd, hwEq] using hOTrace)
      (by simpa only [out, I, hEnd, hwEq, ← hc, ← hT] using hData)
  simp only [hEnd, hwEq] at hterminal'
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 (-wEnd)) : -t ∈ Icc wEnd 0 :=
    ⟨by simpa only [neg_neg] using neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩
  have hjets (t : ℝ) (ht : t ∈ Icc 0 (-wEnd)) := hterminal' (-t) (hcoord t ht)
  have hAbs (t : ℝ) (ht : t ∈ Icc 0 (-wEnd)) : |-t| = t :=
    (abs_neg t).trans (abs_of_nonneg ht.1)
  have hrnew : DifferentiableOn ℝ r P :=
    hnew.2.2.2.1.differentiableOn (by norm_num)
  have hredge (V : ℝ) (hV : V ∈ Icc VEnd 0) :
      r (uEnd,w V) = E.radius (uEnd,V) :=
    (hR (uEnd,V) ⟨⟨huEnd,le_rfl⟩,hV⟩).trans (hR0 V hV)
  have hApprox := happrox uIn (carrier UA hU0A) eps V0 he he16 huEnd hV0 D E
    hsol hcenter hdR hdO O r hrnew hredge hOTrace
  have hLog := hlog uIn (carrier UL hU0L) eps V0 he he16 huEnd hV0 D E
    hsol hcenter hdR hdO Oold rold O r hrold hrnew hR0 hO0 hR hO hdisp
  have hedge := strip_prescribed_outgoing_radius_pos n he huEnd hV0 D E r hrnew hredge
  have ha : 0 ≤ a := by rw [← hc]; positivity
  have hRzero (p : ℝ × ℝ) (hp : p ∈ P) : 0 ≤ r p :=
    (by positivity : 0 ≤ |p.1|/4).trans
      (hpositive ha huR huNeg hL hnew (fun u hm => (hN u hm).1) hedge p hp).1
  have hpos := strip_radius_partialV_pos hL hnew hRzero hedge
  have hh := hest T Umax W (neg_pos.mpr huNeg) (neg_lt_neg hu) huM
    (neg_pos.mpr wEndNeg) hW1 hwidthPower aE O r phi
  simp only [T,Umax,W,neg_neg] at hh
  apply hh hnew _
    (fun t ht => by simpa only [hc, hT, (hAbs t ht)] using (hjets t ht).1) hNu
    (fun t ht => by simpa only [hc, hT, (hAbs t ht)] using (hjets t ht).2.1)
    (fun t ht => by simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,
      hc,hT,(hAbs t ht)] using (hjets t ht).2.2.1)
    (fun t ht => by simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,
      hc,hT,(hAbs t ht)] using (hjets t ht).2.2.2.1)
    (fun t ht => by simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,
      hc,hT,(hAbs t ht)] using (hjets t ht).2.2.2.2)
  let ga := gammaApprox L aE uEnd (bondiGamma P O r)
  have hq : 0 ≤ 2*(n : ℝ)-1 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hwidthSq : |wEnd|^((2*(n : ℝ)-1)+1) ≤ K^2*|uEnd|^(a+2) := by
    have hW0 : 0 ≤ W := (neg_pos.mpr wEndNeg).le
    have hT0 : 0 ≤ T := (neg_pos.mpr huNeg).le
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hW0 (n : ℝ)) hwidthPower 2
    rw [← Real.rpow_mul_natCast hW0, mul_pow, ← Real.rpow_mul_natCast hT0] at hpow
    norm_num at hpow
    rw [abs_of_neg wEndNeg,abs_of_neg huNeg]
    change W^((2*(n : ℝ)-1)+1) ≤ K^2*T^(a+2)
    rw [show (2*(n : ℝ)-1)+1 = (n : ℝ)*2 by ring]
    exact hpow
  have hrows := zeroth_field_coefficients_from_bootstrap ha hq hA hB
    (sq_nonneg K) hu huNeg (by rw [abs_of_neg huIn.2]; exact huM.trans hUM1)
    wEndNeg (by rw [abs_of_neg wEndNeg]; exact hW1) hwidthSq
    hnew hpos hApprox (fun p hp => (hLog p hp).1) (fun p hp => (hLog p hp).2) hN
  intro p hp
  obtain ⟨hr0,hr1,hg0,hg1,hga0,hga1,hO0,hO1,hr,hru⟩ := hrows p hp
  let d := |p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1)
  have hpd : 0 < d := by
    have hU : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt huNeg).ne
    dsimp [d]
    positivity
  have hB0 : 0 < B := by linarith
  have hBF : F ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have hBR : R ≤ B' := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBQ : Qc ≤ B' := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBtwo : 2*B ≤ B' := le_max_left _ _
  obtain ⟨_,_,ha0,ha1⟩ := hApprox p hp
  have hga : 0 ≤ ga p := (by positivity : 0 ≤ |p.1|^a/(B*d)).trans ha0
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left hpd.le (by positivity) hBtwo).trans hr0
  · exact hr1.trans (mul_le_mul_of_nonneg_right hBtwo hpd.le)
  · exact (div_le_div_of_nonneg_left hga (by norm_num) (by linarith)).trans hg0
  · exact hg1.trans (mul_le_mul_of_nonneg_right (by linarith) hga)
  · exact (div_le_div_of_nonneg_left (by positivity) (mul_pos hB0 hpd)
      (mul_le_mul_of_nonneg_right (hB2.trans hBtwo) hpd.le)).trans ha0
  · exact ha1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hB2.trans hBtwo) (by positivity)) hpd.le)
  · exact (div_le_div_of_nonneg_left (by positivity) hF hBF).trans hO0
  · exact hO1.trans (mul_le_mul_of_nonneg_right hBF (by positivity))
  · exact hr.trans (mul_le_mul_of_nonneg_right hBR (by positivity))
  · exact hru.trans (mul_le_mul_of_nonneg_right hBQ (by positivity))


end CriticalCollapse.RiiEps
