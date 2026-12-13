module

public import CriticalCollapse.Proofs.Prio7.IncomingLapse

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2 (RR-63D-C2, sections 5.1--5.2): recover
D2uu-r from scalar first differences, absolute lapse/radius differences
and the background incoming lapse bound. The epsilon incoming lapse and
its difference are derived, then inserted into the five-term radius
equation and integrated. No incoming lapse difference or third radius
jet estimate is assumed. Ecap is fixed before the source family; the
source choice E=epsilon/theta permits Ecap=1/theta. -/
theorem rr63Dc2_incomingRadiusFromScalarBounds {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    {L eps u v s d a E Ecap B : ℝ} {gB gE : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hdB : HasCenterData D gB O r phi)
    (hdE : HasCenterData D gE OE rE phiE)
    (hdiag : ∀ t : ℝ, (t,t) ∈ D →
      UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ D} t)
    (hpi : ∀ q ∈ D, q ∈ closure (interior D))
    (huv : u ≤ v) (hv : v < 0) (hU1 : |u| ≤ 1)
    (hd : -1 ≤ d) (ha : a < 1) (hsa : s ≤ a)
    (hE : 0 ≤ E) (hEcap : 0 ≤ Ecap) (hEbound : E ≤ Ecap) (hB : 0 ≤ B)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (heE : eps ≤ E)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hbasic : ∀ t ∈ Ioo u v,
      let q : ℝ × ℝ := (u,t)
      let dr := radiusDifference r rE
      0 ≤ r q ∧ r q ≤ |u| ∧
      |O q| ≤ B*|u/t|^s ∧ |OE q| ≤ B*|u/t|^s ∧
      |OE q-O q| ≤ B*E*|u/t|^a ∧ |partialU D rE q| ≤ 1 ∧
      |dr q| ≤ B*E*(r q)^2*|u| ∧
      |partialU D dr q| ≤ B*E*r q*|u| ∧
      |partialU D (fun z => Real.log (O z)) q| ≤ B/|u|)
    (hscalar : ∀ t ∈ Ioo u v,
      let q : ℝ × ℝ := (u,t)
      let f := scalarDifference phi phiE eps
      |partialU D phi q| ≤ B/|u| ∧
      |partialV D phi q| ≤ B*|u|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ) ∧
      |partialV D phiE q| ≤ B*|u|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ) ∧
      |partialU D f q| ≤ B*E*|u|^d ∧
      |partialV D f q| ≤ B*E*(|u| *|u/t|^a+|u|^d)) :
    let K := 7*B^2+(B^2+|L|/2*B)/(1-a)
    let B1 := B+(1+Ecap)*K
    |partialU D (partialU D (radiusDifference r rE)) (u,v)| ≤
      (|L|/2)*(B1+3*B1^2+B1^3)*E*|u|/(1-a) := by
  intro K B1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hBB1 : B ≤ B1 := by
    exact le_add_of_nonneg_right (show 0 ≤ (1+Ecap)*K by positivity)
  have hKB1 : K ≤ B1 := by
    dsimp [B1]
    nlinarith only [mul_nonneg hEcap hK,hB]
  have hcapB1 : B+K*Ecap ≤ B1 := by
    dsimp [B1]
    nlinarith only [hK]
  have hu : u < 0 := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  apply rr63Dc2_incomingRadiusSecondOnSegment hs he hdB hdE hdiag hpi
    huv hv hU1 ha hsa hE hB1 hseg
  intro t ht
  obtain ⟨hr,hrU,hO,hOE,hOD,hruE,hdr,hdru,hlB⟩ := hbasic t ht
  have hdl : |partialU D (fun z => Real.log (OE z)) (u,t)-
      partialU D (fun z => Real.log (O z)) (u,t)| ≤ K*E/|u| := by
    apply rr63Dc2_incomingLapseBoundOnSegment hs he hdB hdE ht.1.le
      (ht.2.trans hv) hU1 hd ha hE hB he0 he1 heE
      (fun z hz => hseg z ⟨hz.1,hz.2.trans ht.2.le⟩)
      (fun z hz => hpi (u,z) (hseg z ⟨hz.1.le,(hz.2.trans ht.2).le⟩))
    intro z hz
    have hzv : z ∈ Ioo u v := ⟨hz.1,hz.2.trans ht.2⟩
    obtain ⟨bu,bv,bev,bdu,bdv⟩ := hscalar z hzv
    exact ⟨bu,bv,bev,bdu,bdv,(hbasic z hzv).2.2.2.2.1⟩
  have hlE : |partialU D (fun z => Real.log (OE z)) (u,t)| ≤ B1/|u| := by
    have H := abs_sub_le
      (partialU D (fun z => Real.log (OE z)) (u,t))
      (partialU D (fun z => Real.log (O z)) (u,t)) (0 : ℝ)
    simp only [sub_zero] at H
    have hh : B+K*E ≤ B1 := by
      nlinarith only [mul_le_mul_of_nonneg_left hEbound hK,hcapB1]
    have H' := div_le_div_of_nonneg_right hh hU.le
    calc
      _ ≤ K*E/|u|+B/|u| := H.trans (add_le_add hdl hlB)
      _ = (B+K*E)/|u| := by ring
      _ ≤ _ := H'
  refine ⟨hr,hrU,hO.trans ?_,hOE.trans ?_,hOD.trans ?_,hruE,
    hdr.trans ?_,hdru.trans ?_,hlE,hdl.trans ?_⟩
  all_goals gcongr

/-- Graph node RR-63-DC2 (RR-63D-C2, section 5.1, U-4): the
source exponent c^2+theta has a uniform subcritical integration margin.
The coefficient 4n is chosen before either null coordinate. -/
theorem rr63Dc2_subcriticalSourceMargin {n : ℕ} {c theta : ℝ}
    (hn : 4 ≤ n) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (ht : theta ≤ 1/(4*(n : ℝ))) :
    c^2+theta < 1 ∧ 1/(1-(c^2+theta)) ≤ 4*(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcn : 2*(n : ℝ)*c^2 = 2*(n : ℝ)-1 := by
    rw [hc]
    field_simp
  have hden : 0 < 4*(n : ℝ) := by positivity
  have htn' : theta*(4*(n : ℝ)) ≤ 1 := (le_div_iff₀ hden).mp ht
  have htn : 4*(n : ℝ)*theta ≤ 1 := by nlinarith only [htn']
  have hmargin : 1 ≤ 4*(n : ℝ)*(1-(c^2+theta)) := by
    nlinarith only [hcn,htn]
  have hpos : 0 < 1-(c^2+theta) := by
    nlinarith only [hmargin,hn0]
  exact ⟨by linarith only [hpos],(div_le_iff₀ hpos).mpr hmargin⟩

/-- Graph node RR-63-DC2 (RR-63D-C2, sections 0.1 and 5.1): the
source choice theta=eta/(40n), eta<=1 satisfies every exponent condition
in the incoming lapse integration, with coefficient at most 4n. -/
theorem rr63Dc2_incomingSourceExponents {n : ℕ} {c eta : ℝ}
    (hn : 4 ≤ n) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (heta : eta ∈ Ioc (0 : ℝ) 1) :
    let theta := eta/(40*(n : ℝ))
    let delta := (1-c^2)*(3+2*c^2)/2
    0 < theta ∧ theta ≤ 1 ∧ 0 ≤ delta-4*theta ∧
      c^2+theta < 1 ∧ 1/(1-(c^2+theta)) ≤ 4*(n : ℝ) := by
  intro theta delta
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have ht0 : 0 < theta := div_pos heta.1 (by positivity)
  have htn : 40*(n : ℝ)*theta = eta := by dsimp [theta]; field_simp
  have ht1 : theta ≤ 1 := by nlinarith only [htn,heta.2,hn1,ht0]
  have ht4 : theta ≤ 1/(4*(n : ℝ)) := by
    apply (le_div_iff₀ (show 0 < 4*(n : ℝ) by positivity)).mpr
    nlinarith only [htn,heta.2]
  have hcn : 2*(n : ℝ)*c^2 = 2*(n : ℝ)-1 := by rw [hc]; field_simp
  have hdn : 4*(n : ℝ)*delta = 3+2*c^2 := by
    dsimp only [delta]
    linear_combination -(3+2*c^2)*hcn
  have hd0 : 0 ≤ delta-4*theta := by
    nlinarith only [hdn,htn,heta.2,sq_nonneg c,hn0]
  exact ⟨ht0,ht1,hd0,rr63Dc2_subcriticalSourceMargin hn hc ht4⟩

end CriticalCollapse.Prio7
