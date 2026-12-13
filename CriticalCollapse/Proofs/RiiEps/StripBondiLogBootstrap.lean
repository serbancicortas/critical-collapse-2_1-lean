module

public import CriticalCollapse.Proofs.RiiEps.StripBondiTransport
public import CriticalCollapse.Proofs.RiiEps.StripTransportWidth
public import CriticalCollapse.Proofs.RiiEps.SourceDataWidth
public import CriticalCollapse.Proofs.RiiEps.ZerothFieldCoefficients

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2 GammaCe Elem Rrx294

/-- Graph node RIIE2-M (STRIP2-CLOSE §2.3 and manuscript L.2723–2728):
analytic reduction from the closed characteristic problem and the logarithmic
bootstrap. The radius and incoming-radius errors are transported from the
incoming edge. The approximate fields are the explicit source fields. -/
theorem strip_bondi_from_log_bootstrap (n : ℕ) (hn : 4 ≤ n)
    (L eta : ℝ) (hL : L < 0) (heta : 0 < eta) (A B : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ M > 0,
    ∀ uIn ∈ Ico (-U0) 0,
    ∃ epsStar > 0, epsStar ≤ 1/16 ∧
    ∀ eps V0 : ℝ,
    ∀ (D : NonCollapsingInteriorData (sourceConeCutoff eps) eps L)
      (Edata : NonCollapsingExteriorData D (epsilonSeam (b0c n) L eps)
        (epsilonVSeam n (b0c n) L eps) V0),
    ∀ Omega2 r phi : ℝ × ℝ → ℝ,
    0 < eps → eps ≤ epsStar → 0 ≤ V0 →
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
    let W := -wEnd
    IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi →
    let P := strip uIn uEnd wEnd
    let g := bondiGamma P Omega2 r
    let ga := gammaApprox L aE uEnd g
    let ra := radiusVApprox L aE uEnd g (partialV P r)
    (∀ p ∈ P, 0 < partialV P r p) →
    (∀ p ∈ P,
      let d := |p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1)
      d/B ≤ ra p ∧ ra p ≤ B*d ∧
      |p.1|^a/(B*d) ≤ ga p ∧ ga p ≤ B*|p.1|^a/d) →
    (∀ p ∈ P, |Real.log (g p/ga p)| ≤ (1/2 : ℝ)) →
    (∀ p ∈ P, |Real.log (partialV P r p/ra p)| ≤ (1/2 : ℝ)) →
    (∀ u ∈ Icc uIn uEnd,
      |r (u,wEnd)-|u|/2| ≤ A*|u|^(a+2) ∧
      |partialU P r (u,wEnd)+1/2| ≤ A*|u|^(a+1)) →
    (∀ t ∈ Icc 0 W,
      |Real.sqrt (r (uEnd,-t))*partialV (strip uIn uEnd wEnd) phi (uEnd,-t)| ≤
        A*(T^(a+3/2)+t^((n : ℝ)-1))) →
    (∀ U ∈ Icc T Umax,
      |Real.sqrt (r (-U,wEnd))*partialU (strip uIn uEnd wEnd) phi (-U,wEnd)| ≤
        A*U^(-(1/2) : ℝ)) →
    (∀ t ∈ Icc 0 W,
      |partialV (strip uIn uEnd wEnd) (fun p => Real.log (Omega2 p)) (uEnd,-t)| ≤
        A*(T^(a+1)+t^((n : ℝ)-1-n/(a+2)))) →
    (∀ t ∈ Icc 0 W,
      |partialV (strip uIn uEnd wEnd) (partialV (strip uIn uEnd wEnd) phi) (uEnd,-t)| ≤
        A*(T^(2*a+2)+t^((n : ℝ)-2)*T^(-(1/2) : ℝ))) →
    (∀ t ∈ Icc 0 W,
      let D := strip uIn uEnd wEnd
      |partialV D (partialV D (fun q => Real.log (Omega2 q))) (uEnd,-t)| ≤
        A*(T^(2*a+2)+t^((n : ℝ)-2-n/(a+2)))) →
    (∀ t ∈ Icc 0 W,
      let D := strip uIn uEnd wEnd
      |partialV D (partialV D (partialV D phi)) (uEnd,-t)| ≤
        A*(T^(3*a+3)+t^((n : ℝ)-3)*T^(-(1/2):ℝ)+t^((n : ℝ)-2-n/(a+2))*T^(a+1))) →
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
  let R := A+2*B*(1+K^2)
  let F := 4*B^2
  let Q := A+|L| * F*(R+1)/2
  let B' := max (2*B) (max F (max R Q))
  have hB2 : B ≤ 2*B := by linarith
  have hB' : 1 ≤ B' := hB.trans (hB2.trans (le_max_left _ _))
  obtain ⟨UM,hUM,hUM1,M,hM,hest⟩ :=
    strip_bondi_from_closed_solution n A B' K L eta hn hL heta hA hB' hK
  let U0 := min UG (min UW UM)
  have hU0G : U0 ≤ UG := min_le_left _ _
  have hU0W : U0 ≤ UW := (min_le_right _ _).trans (min_le_left _ _)
  have hU0M : U0 ≤ UM := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U0,lt_min hUG (lt_min hUW hUM),hU0G.trans hUG1,M,hM,?_⟩
  intro uIn huIn
  have huG : uIn ∈ Ico (-UG) 0 := ⟨(neg_le_neg hU0G).trans huIn.1,huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨(neg_le_neg hU0W).trans huIn.1,huIn.2⟩
  have huM : -uIn ≤ UM := (neg_le.mp huIn.1).trans hU0M
  let k := Real.log 2/(n : ℝ)
  let H := max 1 (|L|^2)
  let Ewidth := min (min (1/16 : ℝ) (k^3/(27*(4*Cbg*H+1)))) (k^3/(27*(H+1)))
  let Ecut := Real.log 2/(|Real.log (-uIn)|+1)
  obtain ⟨hEcut,hcut⟩ := source_cutoff_after_cone huIn.2
  refine ⟨min Ewidth Ecut,lt_min hEwidth hEcut,(min_le_left _ _).trans hEwidth16,?_⟩
  intro eps V0 D Edata Omega2 r phi heps hepsStar hV0 S hsol hcenter hradius hlapse
    gammaB uEnd wEnd aE a T Umax W hsolW P g ga ra hpos happ hH3 hH4 hN0
    hDT hN hDTL hDTP hDTL2 hDT3
  have hew : eps ≤ Ewidth := hepsStar.trans (min_le_left _ _)
  have hec : eps ≤ Ecut := hepsStar.trans (min_le_right _ _)
  have he16 : eps ≤ 1/16 := hew.trans hEwidth16
  obtain ⟨hu,huEnd⟩ := hcut eps heps hec
  obtain ⟨_,_,hw,hw2,_⟩ :=
    hwidth uIn huG eps heps hew hu.le V0 hV0 D Edata hsol hcenter hradius hlapse
  have hWp := htransportWidth uIn huW eps heps he16 hu.le V0 hV0 D Edata hsol hcenter hradius hlapse
  have hc : (b0c n)^2 = a := b0Par_c_sq n hn
  change wEnd < 0 at hw
  change |wEnd| ≤ eps^2 at hw2
  change |wEnd|^(n : ℝ) ≤ K*|uEnd|^(((b0c n)^2+2)/2) at hWp
  have hwidthPower : W^(n : ℝ) ≤ K*T^((a+2)/2) := by
    rw [abs_of_neg hw,abs_of_neg huEnd,hc] at hWp
    exact hWp
  have hW1 : W ≤ 1 := by
    rw [abs_of_neg hw] at hw2
    change -wEnd ≤ 1
    have he1 : eps ≤ 1 := by linarith
    nlinarith only [hw2,he1,mul_nonneg heps.le (sub_nonneg.mpr he1)]
  have hh := hest T Umax W (neg_pos.mpr huEnd) (neg_lt_neg hu) huM (neg_pos.mpr hw) hW1
    hwidthPower aE Omega2 r phi
  simp only [T,Umax,W,neg_neg] at hh
  apply hh hsolW _ hDT hN hDTL hDTP hDTL2 hDT3
  have ha : 0 ≤ a := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [a]
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hq : 0 ≤ 2*(n : ℝ)-1 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hwidthSq : |wEnd|^((2*(n : ℝ)-1)+1) ≤ K^2*|uEnd|^(a+2) := by
    have hW0 : 0 ≤ W := (neg_pos.mpr hw).le
    have hT0 : 0 ≤ T := (neg_pos.mpr huEnd).le
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hW0 (n : ℝ)) hwidthPower 2
    rw [← Real.rpow_mul_natCast hW0, mul_pow, ← Real.rpow_mul_natCast hT0] at hpow
    norm_num at hpow
    rw [abs_of_neg hw,abs_of_neg huEnd]
    change W^((2*(n : ℝ)-1)+1) ≤ K^2*T^(a+2)
    rw [show (2*(n : ℝ)-1)+1 = (n : ℝ)*2 by ring]
    exact hpow
  have hrows := zeroth_field_coefficients_from_bootstrap ha hq hA hB
    (sq_nonneg K) hu huEnd (by rw [abs_of_neg huIn.2]; exact huM.trans hUM1)
    hw (by rw [abs_of_neg hw]; exact hW1) hwidthSq
    hsolW hpos happ hH3 hH4 hN0
  intro p hp
  obtain ⟨hr0,hr1,hg0,hg1,hga0,hga1,hO0,hO1,hr,hru⟩ := hrows p hp
  let d := |p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1)
  have hpd : 0 < d := by
    have hU : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt huEnd).ne
    dsimp [d]
    positivity
  have hB0 : 0 < B := by linarith
  have hBF : F ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have hBR : R ≤ B' := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBQ : Q ≤ B' := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBtwo : 2*B ≤ B' := le_max_left _ _
  obtain ⟨_,_,ha0,ha1⟩ := happ p hp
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
