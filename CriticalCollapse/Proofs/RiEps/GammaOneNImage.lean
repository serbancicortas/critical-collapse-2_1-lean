module

public import CriticalCollapse.Proofs.RiEps.BondiCompactCubic
public import CriticalCollapse.Proofs.RiEps.GammaOneNSource
public import CriticalCollapse.Proofs.RiEps.GammaBarActual

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the missing
one-n gamma bounds hold for actual Bondi-image fields, with the inverse
chart and null conversion constructed. Constants precede the solution,
point and scales. Full source coefficient instantiation is separate. -/
theorem gammaOneN_onBondiImage (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → IsCompact D →
      D ⊆ closure (interior D) →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) → ∀ {p : ℝ × ℝ}, p ∈ D →
      ∀ {U V X : ℝ}, 0 < U → 0 < V → 0 ≤ X →
      |partialV D (partialV D r) p| ≤ B/V →
      |O p/partialV D r p| ≤ B*X →
      |partialU D (fun q => O q/partialV D r q) p| ≤ B*X/U →
      |r p*(partialV D phi p)^2/partialV D r p| ≤ B/V →
      |partialV D (fun q => r q*(partialV D phi q)^2/partialV D r q) p| ≤ B/V^2 →
      |partialU D (fun q => r q*(partialV D phi q)^2/partialV D r q) p| ≤ B/(U*V) →
      |partialV D (partialU D (fun q => r q*(partialV D phi q)^2/partialV D r q)) p| ≤ B/(U*V^2) →
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let G := fun q => O q/partialV D r q
      let GB := fun q => G (inv q)
      let bar := fun q => -2*partialU D r (inv q)
      let N := fun q => BondiConv2.bondiN BE (bar q) GB q
      |N (chart p)| ≤ C*X/U ∧
      |partialV BE N (chart p)| ≤ C*X/(U*V) ∧
      |partialV BE (partialV BE N) (chart p)| ≤ C*X/(U*V^2) := by
  let C := 1+B+40*B^2+176*B^3
  have hC0 : B ≤ C := by dsimp [C]; nlinarith only [sq_nonneg B,show 0 ≤ B^3 by positivity]
  have hC1 : 8*B^2 ≤ C := by dsimp [C]; nlinarith only [hB,sq_nonneg B,show 0 ≤ B^3 by positivity]
  have hC2 : 32*B^2+176*B^3 ≤ C := by dsimp [C]; nlinarith only [hB,sq_nonneg B]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O r phi Lambda hs hcompact hclosure hsections hP p hp U V X hU hV hX hh hg hgu hs0 hsv hsu hsuv
    chart BE inv G GB bar N
  have hpos : ∀ q ∈ D, 0 < partialV D r q := fun q hq => by linarith only [hP q hq]
  have hG : ContDiffOn ℝ 3 G D := hs.2.2.1.div
    (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1) (fun q hq => (hpos q hq).ne')
  have H := (bondi_oneN_on_compactImage hs.2.1 hcompact hsections
    (hs.2.2.2.1.of_le (by norm_num)) hG hpos).2 p hp
  change N (chart p) = partialU D G p ∧
    partialV BE N (chart p) = partialV D (partialU D G) p/partialV D r p ∧
    partialV BE (partialV BE N) (chart p) =
      partialV D (partialV D (partialU D G)) p/(partialV D r p)^2-
      partialV D (partialV D r) p*partialV D (partialU D G) p/(partialV D r p)^3 at H
  have Hnum := gammaOneN_nullRepresentatives_of_solution hs hclosure hP hp
    hB hU hV hX hh hg hgu hs0 hsv hsu hsuv
  rw [H.1,H.2.1,H.2.2]
  exact ⟨hgu.trans (by gcongr),Hnum.1.trans (by gcongr),Hnum.2.trans (by gcongr)⟩

/-- Graph node RIE-BCU ( §4): all three
one-n gammabar bounds on the actual Bondi image, including the second
radial derivative. The primitive fourth-radius jets supply the numerical
input, and the true inverse chart supplies the coordinate derivatives. -/
theorem gammaBar_oneN_onBondiImage (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → IsCompact D → D ⊆ closure (interior D) →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      ContDiffOn ℝ 4 r D → (∀ q ∈ D, 1/4 ≤ partialV D r q) →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V A : ℝ}, 0 ≤ U → 0 < V → 0 ≤ A →
      |partialV D (partialV D r) p| ≤ B/V →
      |partialU D (partialU D r) p| ≤ B*U →
      |partialU D (partialU D (partialV D r)) p| ≤ B*A →
      |partialU D (partialU D (partialV D (partialV D r))) p| ≤ B*A/V →
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let bar := fun q => -2*partialU D r (inv q)
      let N := fun q => BondiConv2.bondiN BE (bar q) bar q
      |N (chart p)| ≤ C*U ∧
      |partialV BE N (chart p)| ≤ C*A ∧
      |partialV BE (partialV BE N) (chart p)| ≤ C*A/V := by
  obtain ⟨C,hC,HC⟩ := gammaBar_oneN_weighted B hB
  refine ⟨C,hC,?_⟩
  intro D r hD hcompact hclosure hsections hr hP p hp U V A hU hV hA hh hruu hruuv hruuvv
    chart BE inv bar N
  let gb := fun q => -2*partialU D r q
  have hgb : ContDiffOn ℝ 3 gb D :=
    contDiffOn_const.mul (contDiffOn_partialU (n := 3) hr hD)
  have H := (bondi_oneN_on_compactImage hD hcompact hsections
    (hr.of_le (by norm_num)) hgb (fun q hq => by linarith only [hP q hq])).2 p hp
  change N (chart p) = partialU D gb p ∧
    partialV BE N (chart p) = partialV D (partialU D gb) p/partialV D r p ∧
    partialV BE (partialV BE N) (chart p) =
      partialV D (partialV D (partialU D gb)) p/(partialV D r p)^2-
      partialV D (partialV D r) p*partialV D (partialU D gb) p/(partialV D r p)^3 at H
  rw [H.1,H.2.1,H.2.2]
  exact HC hD hclosure hr hp hU hV hA (hP p hp) hh hruu hruuv hruuvv

end CriticalCollapse.RiEps
