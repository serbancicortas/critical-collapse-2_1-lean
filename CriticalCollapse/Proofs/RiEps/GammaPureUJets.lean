module

public import CriticalCollapse.Proofs.RiEps.RadiusPureFourth
public import CriticalCollapse.Proofs.RiEps.LapsePureJets
public import CriticalCollapse.Proofs.RiEps.GammaTransport

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.9, U10): the actual
first-u log-gamma identity comes from its definition and the primitive
radius equation, with within-domain quotient and log derivatives. -/
theorem gamma_logU_of_solution
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hP : ∀ q ∈ D, 0 < partialV D r q) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => Real.log (O q/partialV D r q)) p =
      partialU D (fun q => Real.log (O q)) p-(Lambda/2)*(O p/partialV D r p)*r p := by
  have hrP : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hs.2.2.2.1 hs.2.1
  have he : EqOn (fun q => Real.log (O q/partialV D r q))
      (fun q => Real.log (O q)-Real.log (partialV D r q)) D := by
    intro q hq
    exact Real.log_div (hs.2.2.2.2.2.1 q hq).ne' (hP q hq).ne'
  rw [partialU_congr he hp,partialU_sub (hs.2.1 p hp)
    (((hs.2.2.1.differentiableOn (by norm_num)) p hp).log (hs.2.2.2.2.2.1 p hp).ne')
    (((hrP.differentiableOn (by norm_num)) p hp).log (hP p hp).ne'),
    GT03.partialU_log (hs.2.1 p hp) ((hrP.differentiableOn (by norm_num)) p hp) (hP p hp).ne']
  have H := (hs.2.2.2.2.2.2 p hp).2.1
  have heq : partialU D (partialV D r) p = (Lambda/2)*O p*r p := by linarith only [H]
  rw [heq]
  ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.9, U10): second and
third pure-u log-gamma identities and the mixed u-v identity for the
actual C3 solution. Higher gamma jets on the right have lower order
than the corresponding log-gamma jet, preserving the noncircular order. -/
theorem gamma_logU_higher_jets
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hP : ∀ q ∈ D, 0 < partialV D r q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let G := fun q => O q/partialV D r q
    let L := fun q => Real.log (O q)
    let H := fun q => Real.log (G q)
    (partialU D (partialU D H) p = partialU D (partialU D L) p-
      (Lambda/2)*(r p*partialU D G p+G p*partialU D r p)) ∧
    (partialU D (partialU D (partialU D H)) p = partialU D (partialU D (partialU D L)) p-
      (Lambda/2)*(r p*partialU D (partialU D G) p+
        2*partialU D r p*partialU D G p+G p*partialU D (partialU D r) p)) ∧
    (partialU D (partialV D H) p = partialU D (partialV D L) p-
      (Lambda/2)*(r p*partialV D G p+G p*partialV D r p)) := by
  intro G L H
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hPv3 : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hs.2.2.2.1 hs.2.1
  have hG : ContDiffOn ℝ 3 G D := hs.2.2.1.div hPv3 (fun q hq => (hP q hq).ne')
  have hL : ContDiffOn ℝ 3 L D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hH : ContDiffOn ℝ 3 H D := hG.log (fun q hq =>
    (div_pos (hs.2.2.2.2.2.1 q hq) (hP q hq)).ne')
  have hUL : ContDiffOn ℝ 2 (partialU D L) D := contDiffOn_partialU hL hs.2.1
  have hGr : ContDiffOn ℝ 2 (fun q => G q*r q) D := (hG.of_le (by norm_num)).mul hr2
  have he : EqOn (partialU D H) (fun q => partialU D L q-(Lambda/2)*(G q*r q)) D := by
    intro q hq
    have H := gamma_logU_of_solution hs hP hq
    dsimp only [G,L]
    linarith only [H]
  have hF : ContDiffOn ℝ 2 (fun q => (Lambda/2)*(G q*r q)) D := contDiffOn_const.mul hGr
  have heU : EqOn (partialU D (partialU D H))
      (partialU D (fun q => partialU D L q-(Lambda/2)*(G q*r q))) D :=
    fun q hq => partialU_congr he hq
  have hconstU : EqOn (partialU D (fun q => (Lambda/2)*(G q*r q)))
      (fun q => (Lambda/2)*partialU D (fun q => G q*r q) q) D :=
    fun q hq => GT03.partialU_const_mul (Lambda/2) (hs.2.1 q hq)
      ((hGr.differentiableOn (by norm_num)) q hq)
  have dG := (hG.differentiableOn (by norm_num)) p hp
  have dr := (hr2.differentiableOn (by norm_num)) p hp
  refine ⟨?_,?_,?_⟩
  · rw [heU hp,partialU_sub (hs.2.1 p hp)
      ((hUL.differentiableOn (by norm_num)) p hp) ((hF.differentiableOn (by norm_num)) p hp),
      hconstU hp]
    dsimp only
    rw [partialU_mul (hs.2.1 p hp) dG dr]
    ring
  · rw [partialU_congr heU hp,partialU_secondSub hs.2.1 hUL hF hp,
      partialU_congr hconstU hp,GT03.partialU_const_mul (Lambda/2) (hs.2.1 p hp)
        (differentiableWithinAt_partialU hGr hs.2.1 hp),
      partialU_secondProduct hs.2.1 (hG.of_le (by norm_num)) hr2 hp]
    ring
  · rw [partialU_partialV_comm (hH.of_le (by norm_num)) hs.2.1 hp (hclosure hp),
      partialV_congr he hp,partialV_sub (hs.2.1 p hp)
        ((hUL.differentiableOn (by norm_num)) p hp) ((hF.differentiableOn (by norm_num)) p hp),
      GT03.partialV_const_mul (Lambda/2) (hs.2.1 p hp) ((hGr.differentiableOn (by norm_num)) p hp),
      partialV_mul (hs.2.1 p hp) dG dr,
      ← partialU_partialV_comm (hL.of_le (by norm_num)) hs.2.1 hp (hclosure hp)]
    ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.9, U11): all three
pure-u gamma jets follow by differentiating the exponential relation.
The third-order formula uses only finite C3 gamma regularity. -/
theorem gamma_pureU_log_jets
    {D : Set (ℝ × ℝ)} {G : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 3 G D)
    (hpos : ∀ q ∈ D, 0 < G q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let H := fun q => Real.log (G q)
    (partialU D G p = G p*partialU D H p) ∧
    (partialU D (partialU D G) p = G p*(partialU D (partialU D H) p+(partialU D H p)^2)) ∧
    (partialU D (partialU D (partialU D G)) p =
      G p*(partialU D (partialU D (partialU D H)) p+
        3*partialU D H p*partialU D (partialU D H) p+(partialU D H p)^3)) := by
  intro H
  have hH : ContDiffOn ℝ 3 H D := hG.log (fun q hq => (hpos q hq).ne')
  have hG2 : ContDiffOn ℝ 2 G D := hG.of_le (by norm_num)
  have hHU2 : ContDiffOn ℝ 2 (partialU D H) D := contDiffOn_partialU hH hD
  have he (q : ℝ × ℝ) (hq : q ∈ D) := (squaredLapse_pureU_jets hD hG2 hpos hq).1
  have h1 := (squaredLapse_pureU_jets hD hG2 hpos hp).1
  have h2 := (squaredLapse_pureU_jets hD hG2 hpos hp).2
  refine ⟨h1,h2,?_⟩
  have heU : EqOn (partialU D (partialU D G))
      (partialU D (fun q => G q*partialU D H q)) D := fun q hq => partialU_congr he hq
  rw [partialU_congr heU hp,partialU_secondProduct hD hG2 hHU2 hp,h1,h2]
  ring

end CriticalCollapse.RiEps
