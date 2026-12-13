module

public import CriticalCollapse.Proofs.RiEps.GammaPureUJets
public import CriticalCollapse.Proofs.RiEps.GammaDifferenceJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 1): the actual
log-gamma u-difference is the lapse u-difference minus the radius/gamma
product difference. Both solutions are evaluated at the same point. -/
theorem gammaDifference_logU_source
    {D : Set (ℝ × ℝ)} {Lambda : ℝ} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (he : IsDoubleNullSolution 3 Lambda D OE rE phiE)
    (hP : ∀ q ∈ D, 0 < partialV D r q)
    (hPE : ∀ q ∈ D, 0 < partialV D rE q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let G := fun q => O q/partialV D r q
    let GE := fun q => OE q/partialV D rE q
    let Xi := fun q => Real.log (GE q)-Real.log (G q)
    partialU D Xi p =
      partialU D (fun q => Real.log (OE q)-Real.log (O q)) p-
        (Lambda/2)*((GE p-G p)*rE p+G p*(rE p-r p)) := by
  intro G GE Xi
  have hG : ContDiffOn ℝ 3 G D := hs.2.2.1.div
    (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1) (fun q hq => (hP q hq).ne')
  have hGE : ContDiffOn ℝ 3 GE D := he.2.2.1.div
    (contDiffOn_partialV (n := 3) he.2.2.2.1 hs.2.1) (fun q hq => (hPE q hq).ne')
  have hLG := hG.log (fun q hq => (div_pos (hs.2.2.2.2.2.1 q hq) (hP q hq)).ne')
  have hLGE := hGE.log (fun q hq => (div_pos (he.2.2.2.2.2.1 q hq) (hPE q hq)).ne')
  have hL := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hLE := he.2.2.1.log (fun q hq => (he.2.2.2.2.2.1 q hq).ne')
  dsimp only [Xi]
  rw [partialU_sub (hs.2.1 p hp)
    (hLGE.differentiableOn (by norm_num) p hp) (hLG.differentiableOn (by norm_num) p hp),
    partialU_sub (hs.2.1 p hp)
      (hLE.differentiableOn (by norm_num) p hp) (hL.differentiableOn (by norm_num) p hp)]
  rw [gamma_logU_of_solution he hPE hp,gamma_logU_of_solution hs hP hp]
  dsimp only [G,GE]
  ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 1): the source
product expansion yields the sharp epsilon/U bound, retaining the
logarithmic scale absorption and both geometric radius gains. This is
an algebraic component, not an extra named predecessor contract. -/
theorem gammaDifference_logU_algebra
    {B U w r rE G GE dL eps ell Lambda : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hw : 0 ≤ w)
    (heps : 0 ≤ eps) (hrE : |rE| ≤ 3*r)
    (hLambda : |Lambda/2| ≤ B)
    (hDL : |dL| ≤ B*eps/U) (hG : |G| ≤ B*w)
    (hDG : |GE-G| ≤ B*eps*w*ell) (hDR : |rE-r| ≤ B*eps*r^2*U)
    (hlogscale : r*U*w*ell ≤ B) (hrscale : r^2*w ≤ B) :
    |dL-(Lambda/2)*((GE-G)*rE+G*(rE-r))| ≤
      (B+3*B^3+B^4)*eps/U := by
  have h1 : |GE-G| *|rE| ≤ 3*B^2*eps/U := by
    calc
      _ ≤ (B*eps*w*ell)*(3*r) := by
        exact mul_le_mul hDG hrE (abs_nonneg _) ((abs_nonneg _).trans hDG)
      _ = (3*B*eps/U)*(r*U*w*ell) := by field_simp
      _ ≤ (3*B*eps/U)*B := by gcongr
      _ = _ := by ring
  have h2 : |G| *|rE-r| ≤ B^3*eps/U := by
    calc
      _ ≤ (B*w)*(B*eps*r^2*U) := by gcongr
      _ = B^2*eps*U*(r^2*w) := by ring
      _ ≤ B^2*eps*U*B := by gcongr
      _ ≤ B^3*eps/U := by
        have hUi : U ≤ 1/U := by
          apply (le_div_iff₀ hU).2
          nlinarith only [hU,hU1]
        calc
          _ = B^3*eps*U := by ring
          _ ≤ B^3*eps*(1/U) := by gcongr
          _ = _ := by ring
  calc
    _ ≤ |dL|+|Lambda/2| *(|GE-G| *|rE|+|G| *|rE-r|) := by
      have H := abs_sub dL ((Lambda/2)*((GE-G)*rE+G*(rE-r)))
      rw [abs_mul] at H
      exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by simpa only [abs_mul] using abs_add_le ((GE-G)*rE) (G*(rE-r))) (abs_nonneg _)))
    _ ≤ B*eps/U+B*(3*B^2*eps/U+B^3*eps/U) := by gcongr
    _ = _ := by ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Steps 2–3): the
mixed and second-u logarithmic difference sources follow from the
primitive first-u identity. Only finite C3 solution regularity is used. -/
theorem gammaDifference_logU_higher_sources
    {D : Set (ℝ × ℝ)} {Lambda : ℝ} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (he : IsDoubleNullSolution 3 Lambda D OE rE phiE)
    (hclosure : D ⊆ closure (interior D))
    (hP : ∀ q ∈ D, 0 < partialV D r q)
    (hPE : ∀ q ∈ D, 0 < partialV D rE q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let G := fun q => O q/partialV D r q
    let GE := fun q => OE q/partialV D rE q
    let Xi := fun q => Real.log (GE q)-Real.log (G q)
    let DL := fun q => Real.log (OE q)-Real.log (O q)
    partialU D (partialV D Xi) p = partialU D (partialV D DL) p-
      (Lambda/2)*(partialV D GE p*rE p+GE p*partialV D rE p-
        partialV D G p*r p-G p*partialV D r p) ∧
    partialU D (partialU D Xi) p = partialU D (partialU D DL) p-
      (Lambda/2)*(partialU D GE p*rE p+GE p*partialU D rE p-
        partialU D G p*r p-G p*partialU D r p) := by
  intro G GE Xi DL
  have hG : ContDiffOn ℝ 3 G D := hs.2.2.1.div
    (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1) (fun q hq => (hP q hq).ne')
  have hGE : ContDiffOn ℝ 3 GE D := he.2.2.1.div
    (contDiffOn_partialV (n := 3) he.2.2.2.1 hs.2.1) (fun q hq => (hPE q hq).ne')
  have hXi : ContDiffOn ℝ 3 Xi D :=
    (hGE.log (fun q hq => (div_pos (he.2.2.2.2.2.1 q hq) (hPE q hq)).ne')).sub
      (hG.log (fun q hq => (div_pos (hs.2.2.2.2.2.1 q hq) (hP q hq)).ne'))
  have hDL : ContDiffOn ℝ 3 DL D :=
    (he.2.2.1.log (fun q hq => (he.2.2.2.2.2.1 q hq).ne')).sub
      (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne'))
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrE : ContDiffOn ℝ 2 rE D := he.2.2.2.1.of_le (by norm_num)
  let H := fun q => GE q*rE q-G q*r q
  have hH : ContDiffOn ℝ 2 H D :=
    ((hGE.of_le (by norm_num)).mul hrE).sub ((hG.of_le (by norm_num)).mul hr)
  have hfirst : EqOn (partialU D Xi)
      (fun q => partialU D DL q-(Lambda/2)*H q) D := by
    intro q hq
    have h := gammaDifference_logU_source hs he hP hPE hq
    change partialU D Xi q = partialU D DL q-(Lambda/2)*
      ((GE q-G q)*rE q+G q*(rE q-r q)) at h
    dsimp only [H]
    linarith only [h]
  have dDL := (contDiffOn_partialU (n := 2) hDL hs.2.1).differentiableOn (by norm_num) p hp
  have dH := hH.differentiableOn (by norm_num) p hp
  have dG := hG.differentiableOn (by norm_num) p hp
  have dGE := hGE.differentiableOn (by norm_num) p hp
  have dr := hr.differentiableOn (by norm_num) p hp
  have drE := hrE.differentiableOn (by norm_num) p hp
  constructor
  · rw [partialU_partialV_comm (hXi.of_le (by norm_num)) hs.2.1 hp (hclosure hp),
      partialV_congr hfirst hp,partialV_sub (hs.2.1 p hp) dDL (dH.const_mul _),
      GT03.partialV_const_mul _ (hs.2.1 p hp) dH,
      ← partialU_partialV_comm (hDL.of_le (by norm_num)) hs.2.1 hp (hclosure hp)]
    dsimp only [H]
    rw [partialV_sub (f := fun q => GE q*rE q) (g := fun q => G q*r q)
      (hs.2.1 p hp) (dGE.mul drE) (dG.mul dr),
      partialV_mul (f := GE) (g := rE) (hs.2.1 p hp) dGE drE,partialV_mul (f := G) (g := r) (hs.2.1 p hp) dG dr]
    ring
  · rw [partialU_congr hfirst hp,partialU_sub (hs.2.1 p hp) dDL (dH.const_mul _),
      GT03.partialU_const_mul _ (hs.2.1 p hp) dH]
    dsimp only [H]
    rw [partialU_sub (f := fun q => GE q*rE q) (g := fun q => G q*r q)
      (hs.2.1 p hp) (dGE.mul drE) (dG.mul dr),
      partialU_mul (f := GE) (g := rE) (hs.2.1 p hp) dGE drE,partialU_mul (f := G) (g := r) (hs.2.1 p hp) dG dr]
    ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 1): the actual
first-u logarithmic difference has its epsilon/U weight from the lapse
and gamma/radius difference source rows. The common coefficient is
chosen before either solution, the cone and epsilon. -/
theorem gammaDifference_logU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {Lambda : ℝ}
      {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi →
      IsDoubleNullSolution 3 Lambda D OE rE phiE →
      (∀ q ∈ D, 0 < partialV D r q) →
      (∀ q ∈ D, 0 < partialV D rE q) → ∀ {p : ℝ × ℝ}, p ∈ D →
      ∀ {U w eps ell : ℝ}, 0 < U → U ≤ 1 → 0 ≤ w → 0 ≤ eps →
      |rE p| ≤ 3*r p → |Lambda/2| ≤ B →
      |partialU D (fun q => Real.log (OE q)-Real.log (O q)) p| ≤ B*eps/U →
      let G := fun q => O q/partialV D r q
      let GE := fun q => OE q/partialV D rE q
      |G p| ≤ B*w → |GE p-G p| ≤ B*eps*w*ell →
      |rE p-r p| ≤ B*eps*(r p)^2*U →
      r p*U*w*ell ≤ B → (r p)^2*w ≤ B →
      |partialU D (fun q => Real.log (GE q)-Real.log (G q)) p| ≤ C*eps/U := by
  let C := 1+B+3*B^3+B^4
  have hK : B+3*B^3+B^4 ≤ C := by dsimp [C]; linarith only []
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D Lambda O r phi OE rE phiE hs he hP hPE p hp U w eps ell hU hU1 hw heps hrE hLambda
    hDL G GE hG hDG hDR hlogscale hrscale
  rw [gammaDifference_logU_source hs he hP hPE hp]
  exact (gammaDifference_logU_algebra hB hU hU1 hw heps hrE hLambda hDL hG hDG hDR
    hlogscale hrscale).trans (by gcongr)

end CriticalCollapse.RiEps
