module

public import CriticalCollapse.Proofs.RiEps.ScalarNormalizedJets
public import CriticalCollapse.Proofs.RiEps.ScalarZeroth

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the entire
normalized scalar source majorant on the actual epsilon region follows
from its prescribed centre datum, the intrinsic scalar rows, and HU's
second/third-u scalar estimates. The scalar value is obtained by
integration, and all mixed-partial identities follow from finite C3.
The coefficient precedes the cone, epsilon, fields and point. -/
theorem scalar_sourceMajorant_onEpsilonRegion (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {uIn uE c Lambda eps d : ℝ} {O r phi : ℝ × ℝ → ℝ},
      let D := NCData.regionIEps uIn uE c Lambda eps
      IsDoubleNullSolution 3 Lambda D O r phi →
      HasCenterData D (phiCenterLog d) O r phi →
      D ⊆ closure (interior D) → d^2 ≤ 1 →
      (∀ q ∈ D, |partialV D phi q| ≤
        B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(1:ℝ)/2))) →
      ∀ p ∈ D, p.2 < 0 → |p.1| ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      let U := |p.1|
      let V := |p.2|
      let X := |p.1/p.2|
      |partialV D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V →
      |partialV D (partialV D (partialV D phi)) p| ≤
        B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2 →
      |partialU D phi p| ≤ B/U →
      |partialU D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/U →
      |partialU D (partialV D (partialV D phi)) p| ≤
        B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/(U*V) →
      |partialU D (partialU D phi) p| ≤ B/U^2*X^(1/2:ℝ) →
      |partialU D (partialU D (partialV D phi)) p| ≤ B/(U^2*V)*X^(1/2:ℝ) →
      |partialU D (partialU D (partialU D phi)) p| ≤ B/U^3*X^(3/2:ℝ) →
      |phi p| ≤ C*U^(-3:ℝ)*X^(s+3) ∧
      ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
        |((partialV D)^[a] ((partialU D)^[j] phi)) p| ≤
          C*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a := by
  obtain ⟨C0,hC0,H0⟩ := scalar_value_coarse_majorant B hB
  let C := C0+B
  have hBC : B ≤ C := by dsimp [C]; linarith only [hC0]
  have hC0C : C0 ≤ C := by dsimp [C]; linarith only [hB]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro uIn uE c Lambda eps d O r phi D hs hdata hclosure hd hfirst p hp hv hU1 s hs0
    U V X hvv hvvv hu huv huvv huu huuv huuu
  have hu0 : p.1 < 0 := hp.2.2.1.trans_lt hv
  have hU : 0 < U := abs_pos.mpr hu0.ne
  have hV : 0 < V := abs_pos.mpr hv.ne
  have hVU : V ≤ U := by
    dsimp only [U,V]
    rw [abs_of_neg hv,abs_of_neg hu0]
    exact neg_le_neg hp.2.2.1
  have hX : 1 ≤ X := by
    dsimp only [X]
    rw [abs_div]
    exact (one_le_div hV).2 hVU
  have hvalue : |phi p| ≤ |d| *|Real.log U|+2*B := by
    have H := scalar_value_onEpsilonRegion hs hdata hB hp hv (by
      intro t ht
      have ht0 : t < 0 := ht.2.trans_lt hv
      have hqt : (p.1,t) ∈ D := ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
      simpa only [abs_of_neg hu0,abs_of_neg ht0] using hfirst (p.1,t) hqt)
    simpa only [U,abs_of_neg hu0] using H
  have Hvalue := H0 hU hU1 hX hs0 hd hvalue
  have Hjets := scalar_normalized_mixedJets hs.2.1 hclosure hs.2.2.2.2.1 hp
    hB hU hV hVU hX hs0 (hfirst p hp) hvv hvvv hu huv huvv huu huuv huuu
  refine ⟨Hvalue.trans (by gcongr),?_⟩
  intro a j haj hpos
  exact (Hjets a j haj hpos).trans (by gcongr)

end CriticalCollapse.RiEps
