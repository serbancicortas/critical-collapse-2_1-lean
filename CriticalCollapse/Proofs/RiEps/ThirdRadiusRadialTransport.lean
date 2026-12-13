module

public import CriticalCollapse.Proofs.RiEps.RadiusMixedFourth
public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2, third outgoing radius input):
normalising the third outgoing radius jet by the positive outgoing
radius slope removes the homogeneous term in its incoming transport.
The remaining source needs only the first two outgoing gamma jets. -/
theorem rieBC3_thirdRadius_normalizedTransport
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hpos : ∀ p ∈ D, 0 < partialV D r p)
    {q : ℝ × ℝ} (hq : q ∈ D) :
    let P := partialV D r
    let K := partialV D P
    let Z := partialV D K
    let G := fun p => O p/P p
    partialU D (fun p => Z p/P p) q =
      (L/2)*(r q*partialV D (partialV D G) q+
        2*(r q*K q/P q+P q)*partialV D G q+3*G q*K q) := by
  intro P K Z G
  have hD := hs.2.1
  have hP : ContDiffOn ℝ 3 P D := contDiffOn_partialV hs.2.2.2.1 hD
  have hK : ContDiffOn ℝ 2 K D := contDiffOn_partialV hP hD
  have hZ : ContDiffOn ℝ 1 Z D := contDiffOn_partialV hK hD
  have hPn (p : ℝ × ℝ) (hp : p ∈ D) : P p ≠ 0 := (hpos p hp).ne'
  have hG : ContDiffOn ℝ 3 G D := hs.2.2.1.div hP hPn
  have hOG : EqOn O (fun p => G p*P p) D := by
    intro p hp
    exact (div_mul_cancel₀ _ (hPn p hp)).symm
  have hO' : EqOn (partialV D O)
      (fun p => partialV D G p*P p+G p*K p) D := by
    intro p hp
    rw [partialV_congr hOG hp]
    exact partialV_mul (hD p hp) (hG.differentiableOn (by norm_num) p hp)
      (hP.differentiableOn (by norm_num) p hp)
  have hO'' : partialV D (partialV D O) q =
      partialV D (partialV D G) q*P q+2*partialV D G q*K q+G q*Z q := by
    have e : EqOn (partialV D O) (partialV D (fun p => G p*P p)) D :=
      fun _ hp => partialV_congr hOG hp
    rw [partialV_congr e hq]
    exact Ria279.ribF2_secondProduct hD (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hq
  have eq := (radius_mixedFourth_equations hs hclosure hq).2.2.2
  change partialU D Z q =
    (L/2)*(r q*partialV D (partialV D O) q+2*P q*partialV D O q+O q*K q) at eq
  rw [hO'',hO' hq,hOG hq] at eq
  have eP : partialU D P q = (L/2)*G q*P q*r q := by
    have h := (hs.2.2.2.2.2.2 q hq).2.1
    change 2*partialU D P q = L*O q*r q at h
    rw [hOG hq] at h
    linarith only [h]
  have hquot := Cont180.partialU_div' (hD q hq) (hPn q hq)
    (hZ.differentiableOn (by norm_num) q hq)
    (hP.differentiableOn (by norm_num) q hq)
  change partialU D (fun p => Z p/P p) q =
    (partialU D Z q*P q-Z q*partialU D P q)/(P q)^2 at hquot
  rw [hquot,eq,eP]
  field_simp [hPn q hq]
  ring

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): the exact characteristic
integral of the normalised third radius jet on a closed incoming
segment. No lapse-derivative estimate is used. -/
theorem rieBC3_thirdRadius_normalizedIntegral
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L a b v : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hpos : ∀ p ∈ D, 0 < partialV D r p)
    (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t,v) ∈ D) :
    let P := partialV D r
    let K := partialV D P
    let Z := partialV D K
    let G := fun p => O p/P p
    Z (a,v)/P (a,v) = Z (b,v)/P (b,v) +
      ∫ t in b..a, (L/2)*(r (t,v)*partialV D (partialV D G) (t,v)+
        2*(r (t,v)*K (t,v)/P (t,v)+P (t,v))*partialV D G (t,v)+3*G (t,v)*K (t,v)) := by
  intro P K Z G
  have hP : ContDiffOn ℝ 3 P D := contDiffOn_partialV hs.2.2.2.1 hs.2.1
  have hK : ContDiffOn ℝ 2 K D := contDiffOn_partialV hP hs.2.1
  have hZ : ContDiffOn ℝ 1 Z D := contDiffOn_partialV hK hs.2.1
  have hW : ContDiffOn ℝ 1 (fun p => Z p/P p) D :=
    hZ.div (hP.of_le (by norm_num)) (fun p hp => (hpos p hp).ne')
  have hFTC := RiiOwnerB.partialU_integral hs.2.1 hW hab hseg
  change Z (a,v)/P (a,v) = Z (b,v)/P (b,v) +
    ∫ t in b..a, partialU D (fun p => Z p/P p) (t,v) at hFTC
  rw [hFTC]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_ge hab] at ht
  exact rieBC3_thirdRadius_normalizedTransport hs hclosure hpos (hseg t ht)

end CriticalCollapse.RiEps
