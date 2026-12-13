module

public import CriticalCollapse.Proofs.RiEps.DifferenceLapseSource
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets
public import CriticalCollapse.Proofs.GarfProv.Solves

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph nodes RIE-HU/RIE-DU (RIEOPEN-CLOSE §§3.5, 4.3): the
second-u logarithmic lapse centre jet follows from the frozen centre
data and the lapse equation, by differentiating the zero first-u trace.
The diagonal uniqueness condition permits one-sided centre endpoints. -/
theorem logLapse_secondU_centre
    {D : Set (ℝ × ℝ)} {Lambda : ℝ} {O r phi : ℝ × ℝ → ℝ}
    {phiG : ℝ → ℝ} (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hd : HasCenterData D phiG O r phi) {t : ℝ} (hp : (t,t) ∈ D)
    (hdiag : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t)
    (hcl : (t,t) ∈ closure (interior D)) :
    partialU D (partialU D (fun q => Real.log (O q))) (t,t) =
      (deriv phiG t)^2/4-Lambda/2 := by
  let L := fun q => Real.log (O q)
  have hL : ContDiffOn ℝ 2 L D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hzero (s : ℝ) (hsp : (s,s) ∈ D) : partialU D L (s,s) = 0 := by
    obtain ⟨_,_,_,_,_,hOu,_⟩ := hd.2 (s,s) hsp rfl
    rw [GT03.partialU_log (hs.2.1 _ hsp) (hs.2.2.1.differentiableOn (by norm_num) _ hsp)
      (hs.2.2.2.2.2.1 _ hsp).ne',hOu]
    simp
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (differentiableWithinAt_partialU hL hs.2.1 hp) hzero hdiag (hs.2.1 _ hp) hp
  have hc := partialU_partialV_comm hL hs.2.1 hp hcl
  have hw := (hs.2.2.2.2.2.2 (t,t) hp).2.2.1
  obtain ⟨_,_,hpu,hpv,hO,_,_⟩ := hd.2 (t,t) hp rfl
  rw [hpu,hpv,hO] at hw
  change partialU D (partialU D L) (t,t) = _
  change partialU D (partialV D L) (t,t) = partialV D (partialU D L) (t,t) at hc
  change 2*partialU D (partialV D L) (t,t) = _ at hw
  nlinarith only [htan,hc,hw]

/-- Graph nodes RIE-HU/RIE-DU (RIEOPEN-CLOSE §3.5): the
prescribed logarithmic datum gives the exact c-squared centre value,
for either sign of c. -/
theorem logLapse_secondU_centre_logData
    {D : Set (ℝ × ℝ)} {Lambda c : ℝ} {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hd : HasCenterData D (phiCenterLog c) O r phi) {t : ℝ}
    (hp : (t,t) ∈ D) (ht : t < 0)
    (hdiag : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t)
    (hcl : (t,t) ∈ closure (interior D)) :
    partialU D (partialU D (fun q => Real.log (O q))) (t,t) =
      c^2/(4*t^2)-Lambda/2 := by
  rw [logLapse_secondU_centre hs hd hp hdiag hcl,GarfProv.phiCenterLog_deriv c ht]
  ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): the actual
second-u lapse-difference centre datum is derived rather than assumed.
It equals -eps(2-eps)c^2/(4t^2), and has the uniform eps/(2t^2)
bound when c^2<=1. -/
theorem lapseDifference_secondU_centre
    {D : Set (ℝ × ℝ)} {Lambda c eps : ℝ}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (he : IsDoubleNullSolution 3 Lambda D OE rE phiE)
    (hd : HasCenterData D (phiCenterLog c) O r phi)
    (hde : HasCenterData D (phiCenterLog ((1-eps)*c)) OE rE phiE)
    {t : ℝ} (hp : (t,t) ∈ D) (ht : t < 0)
    (hdiag : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t)
    (hcl : (t,t) ∈ closure (interior D)) (hc : c^2 ≤ 1)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) :
    let DL := fun q => Real.log (OE q)-Real.log (O q)
    partialU D (partialU D DL) (t,t) = -eps*(2-eps)*c^2/(4*t^2) ∧
    |partialU D (partialU D DL) (t,t)| ≤ eps/(2*t^2) := by
  intro DL
  have hL : ContDiffOn ℝ 3 (fun q => Real.log (O q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hLE : ContDiffOn ℝ 3 (fun q => Real.log (OE q)) D :=
    he.2.2.1.log (fun q hq => (he.2.2.2.2.2.1 q hq).ne')
  have e := (partialU_highOrder_sub hs.2.1 hLE hL hp).1
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have he2 : IsDoubleNullSolution 2 Lambda D OE rE phiE :=
    ⟨le_rfl,he.2.1,he.2.2.1.of_le (by norm_num),he.2.2.2.1.of_le (by norm_num),
      he.2.2.2.2.1.of_le (by norm_num),he.2.2.2.2.2⟩
  have h1 := logLapse_secondU_centre_logData hs2 hd hp ht hdiag hcl
  have h2 := logLapse_secondU_centre_logData he2 hde hp ht hdiag hcl
  have heq : partialU D (partialU D DL) (t,t) = -eps*(2-eps)*c^2/(4*t^2) := by
    rw [e,h1,h2]
    ring
  refine ⟨heq,?_⟩
  have h2eps : 0 ≤ 2-eps := by linarith only [heps1]
  rw [heq,show -eps*(2-eps)*c^2/(4*t^2) = -(eps*(2-eps)*c^2/(4*t^2)) from by ring,
    abs_neg,abs_of_nonneg (by positivity : 0 ≤ eps*(2-eps)*c^2/(4*t^2))]
  have he2 : eps*(2-eps) ≤ 2*eps := by nlinarith only [sq_nonneg eps]
  calc
    _ ≤ (2*eps)*1/(4*t^2) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiEps
