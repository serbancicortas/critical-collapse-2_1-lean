module

public import CriticalCollapse.Proofs.RiEps.GammaCoefficientFirstU
public import CriticalCollapse.Proofs.RiEps.GammaRadialSourceBounds
public import CriticalCollapse.Proofs.RiEps.GammaOneNImage

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): all three sharp
one-n gamma bounds on the actual Bondi image follow from primitive
scalar/radius rows and the zeroth/first-u gamma rows. The entire
S, S_v, S_u, S_uv input is derived internally. Constants are chosen
before the solution, point and scales; full graph supplier
instantiation is a separate obligation. -/
theorem gammaOneN_from_primitiveRows (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → IsCompact D →
      D ⊆ closure (interior D) →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V X s : ℝ},
      0 < U → 0 < V → V ≤ U → 0 ≤ X → X = U/V →
      0 ≤ r p → r p ≤ U → |partialU D r p| ≤ 1 →
      (r p)^2*X^s ≤ M → r p*U*X^s ≤ M →
      |O p/partialV D r p| ≤ B*X^s →
      |partialU D (fun q => O q/partialV D r q) p| ≤ B*X^s/U →
      |partialV D phi p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) →
      |partialU D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/U →
      |partialV D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V →
      |partialV D (partialV D (partialV D phi)) p| ≤
        B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2 →
      |partialV D (partialU D (partialV D phi)) p| ≤
        B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/(U*V) →
      |partialV D (partialV D r) p| ≤ B/V →
      |partialV D (partialV D (partialV D r)) p| ≤ B/V^2 →
      |partialU D (partialV D r) p| ≤ B*r p*X^s →
      |partialV D (partialU D (partialV D r)) p| ≤ B*X^(s+1) →
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let GB := fun q => O (inv q)/partialV D r (inv q)
      let bar := fun q => -2*partialU D r (inv q)
      let N := fun q => BondiConv2.bondiN BE (bar q) GB q
      |N (chart p)| ≤ C*X^s/U ∧
      |partialV BE N (chart p)| ≤ C*X^s/(U*V) ∧
      |partialV BE (partialV BE N) (chart p)| ≤ C*X^s/(U*V^2) := by
  let K := 1+B+4*B^2+(9*B^2+16*B^3)+(12*B^2+16*B^3*M)+
    (26*B^2+48*B^3+(48*B^3+128*B^4)*M)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBK : B ≤ K := by
    dsimp [K]
    have h2 : 0 ≤ B^2 := by positivity
    have h3 : 0 ≤ B^3 := by positivity
    have h4 : 0 ≤ B^4 := by positivity
    nlinarith only [h2,h3,h4,mul_nonneg h3 hM,mul_nonneg h4 hM]
  have hK0 : 4*B^2 ≤ K := by
    dsimp [K]
    nlinarith only [hB,sq_nonneg B,show 0 ≤ B^3 by positivity,
      show 0 ≤ B^3*M by positivity,show 0 ≤ B^4*M by positivity]
  have hKv : 9*B^2+16*B^3 ≤ K := by
    dsimp [K]
    nlinarith only [hB,sq_nonneg B,show 0 ≤ B^3 by positivity,
      show 0 ≤ B^3*M by positivity,show 0 ≤ B^4*M by positivity]
  have hKu : 12*B^2+16*B^3*M ≤ K := by
    dsimp [K]
    nlinarith only [hB,sq_nonneg B,show 0 ≤ B^3 by positivity,
      show 0 ≤ B^3*M by positivity,show 0 ≤ B^4*M by positivity]
  have hKuv : 26*B^2+48*B^3+(48*B^3+128*B^4)*M ≤ K := by
    dsimp [K]
    nlinarith only [hB,sq_nonneg B,show 0 ≤ B^3 by positivity,
      show 0 ≤ B^3*M by positivity]
  obtain ⟨C,hC,H⟩ := gammaOneN_onBondiImage K hK
  refine ⟨C,hC,?_⟩
  intro D O r phi Lambda hs hcompact hclosure hsections hP p hp
    U V X s hU hV hVU hX hXV hr0 hrU hQ hr2 hrUX hg hgu ha hb hc hd he hh hj hk hell
    chart BE inv GB bar N
  have hXs : 0 ≤ X^s := Real.rpow_nonneg hX s
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2' : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 phi D := hs.2.2.2.2.1.of_le (by norm_num)
  obtain ⟨hS,hSv,_hSvv⟩ := gammaCoefficient_radial_bounds hs.2.1 hr3 hs.2.2.2.2.1
    hP hp hB hU hV hVU hr0 hrU ha hc hd hh hj
  have hSu := gammaCoefficient_firstU_bound hs.2.1 hr2' hf2 hp hB hU hV hXs
    hr0 hrU hQ (hP p hp) hr2 ha hb hk
  have hSuv := gammaCoefficient_mixed_bound hs.2.1 hclosure hr3 hs.2.2.2.2.1
    hP hp hB hM hU hV hVU hr0 hrU hQ (by simpa only [← hXV] using hr2)
    (by simpa only [← hXV] using hrUX) ha hb hc he hh
    (by simpa only [← hXV] using hk) (by simpa only [← hXV] using hell)
  exact H hs hcompact hclosure hsections hP hp hU hV hXs
    (hh.trans (by gcongr)) (hg.trans (by gcongr)) (hgu.trans (by gcongr))
    (hS.trans (by gcongr)) (hSv.trans (by gcongr))
    (hSu.trans (by gcongr)) (hSuv.trans (by gcongr))

end CriticalCollapse.RiEps
