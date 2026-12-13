module

public import CriticalCollapse.Proofs.RiEps.GammaOneNPrimitive
public import CriticalCollapse.Proofs.RiEps.BondiSourceCoordinateMajorant

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the complete
classical/frame/coordinate conclusion and both sharp missing second
radial/one-n rows hold simultaneously on the actual Bondi image.
All coefficient jets and chart conversions are proved internally from
primitive rows. This is the numerical assembly component, pending
instantiation of those rows from the full HU/BC3/intrinsic suppliers. -/
theorem bondiFullC3_from_primitiveRows (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → IsCompact D →
      D ⊆ closure (interior D) →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) →
      let G := fun q => O q/partialV D r q
      let bar := fun q => -2*partialU D r q
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let phiB := fun q => phi (inv q)
      let gammaB := fun q => G (inv q)
      let barB := fun q => bar (inv q)
      let N := fun f q => BondiConv2.bondiN BE (barB q) f q
      ∀ p ∈ D, ∀ {U V X s : ℝ},
      0 < U → U ≤ 1 → 0 < V → 1 ≤ X → X = U/V → 0 ≤ s →
      0 ≤ r p → r p ≤ U → |partialU D r p| ≤ 3/4 →
      (r p)^2*X^s ≤ M → r p*U*X^s ≤ M →
      |partialV D (partialV D r) p| ≤ B/V →
      |partialV D (partialV D (partialV D r)) p| ≤ B/V^2 →
      |G p| ≤ B*X^s → |partialU D G p| ≤ B*X^s/U →
      |partialV D phi p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) →
      |partialU D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/U →
      |partialV D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V →
      |partialV D (partialV D (partialV D phi)) p| ≤
        B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2 →
      |partialV D (partialU D (partialV D phi)) p| ≤
        B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/(U*V) →
      |partialU D (partialV D r) p| ≤ B*r p*X^s →
      |partialV D (partialU D (partialV D r)) p| ≤ B*X^(s+1) →
      |partialU D (partialU D r) p| ≤ B*U →
      |partialU D (partialU D (partialV D r)) p| ≤ B*X^s →
      |partialU D (partialU D (partialV D (partialV D r))) p| ≤ B*X^s/V →
      (∀ f ∈ ({phi,G,bar} : Set (ℝ × ℝ → ℝ)),
        |f p| ≤ B*U^(-3:ℝ)*X^(s+3) ∧
        ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
          |((partialV D)^[a] ((partialU D)^[j] f)) p| ≤
            B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a) →
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)), ContDiffOn ℝ 3 f BE) ∧
      |partialV BE (partialV BE (N gammaB)) (chart p)| ≤
        C*X^s/(U*V^2) ∧
      |partialV BE (partialV BE (N barB)) (chart p)| ≤ C*X^s/V ∧
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)),
        ∀ a j : ℕ, a+j ≤ 3 →
          |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤ C*U^(-9:ℝ)*X^(3*s+9) ∧
          |((partialV BE)^[a] ((partialU BE)^[j] f)) (chart p)| ≤
            C*U^(-9:ℝ)*X^(3*s+9)) := by
  obtain ⟨C0,hC0,H0⟩ := bondiCoordinates_from_sourceMajorant B hB
  obtain ⟨C1,hC1,H1⟩ := gammaOneN_from_primitiveRows B M hB hM
  obtain ⟨C2,hC2,H2⟩ := gammaBar_oneN_onBondiImage B hB
  let C := C0+C1+C2
  have h0 : C0 ≤ C := by dsimp [C]; linarith only [hC1,hC2]
  have h1 : C1 ≤ C := by dsimp [C]; linarith only [hC0,hC2]
  have h2 : C2 ≤ C := by dsimp [C]; linarith only [hC0,hC1]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O r phi Lambda hs hcompact hclosure hsections hP
    G bar chart BE inv phiB gammaB barB N p hp U V X s hU hU1 hV hX hXV hS
    hr0 hrU hQ hr2 hrUX hh hj hg hgu ha hb hc hd he hk hell hruu hruuv hruuvv hrows
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hVU : V ≤ U := (one_le_div hV).1 (by simpa only [← hXV] using hX)
  have HG := H1 hs hcompact hclosure hsections hP hp hU hV hVU hX0.le hXV
    hr0 hrU (hQ.trans (by norm_num)) hr2 hrUX hg hgu ha hb hc hd he hh hj hk hell
  have HB := H2 hs.2.1 hcompact hclosure hsections hs.2.2.2.1 hP hp
    hU.le hV (Real.rpow_nonneg hX0.le s) hh hruu hruuv hruuvv
  have H := H0 hs hcompact hsections hclosure hP p hp hQ
    hU hU1 hV hX hXV hS hh hj hrows
  refine ⟨H.1,HG.2.2.trans (by gcongr),HB.2.2.trans (by gcongr),?_⟩
  intro f hf a j haj
  exact ⟨(H.2 f hf a j haj).1.trans (by gcongr),
    (H.2 f hf a j haj).2.trans (by gcongr)⟩

end CriticalCollapse.RiEps
