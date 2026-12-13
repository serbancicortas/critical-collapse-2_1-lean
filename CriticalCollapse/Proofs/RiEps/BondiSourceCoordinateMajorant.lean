module

public import CriticalCollapse.Proofs.RiEps.FrameSourceMajorant
public import CriticalCollapse.Proofs.RiEps.BondiCoordinateMajorant

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the full
classical/frame/coordinate coarse conjunction on the actual Bondi
image follows from normalized source mixed jets of the three physical
fields. All frame bounds, inverse chart identities, coefficient
corrections and coordinate estimates are proved internally. This is
an assembly component pending complete HU/BC3 supplier instantiation,
not a replacement for a full named predecessor conclusion. -/
theorem bondiCoordinates_from_sourceMajorant (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {Lambda : ℝ} {O r phi : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → IsCompact D →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      D ⊆ closure (interior D) → (∀ p ∈ D, 1/4 ≤ partialV D r p) →
      let G := fun q => O q/partialV D r q
      let bar := fun q => -2*partialU D r q
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let phiB := fun q => phi (inv q)
      let gammaB := fun q => G (inv q)
      let barB := fun q => bar (inv q)
      let N := fun f q => BondiConv2.bondiN BE (barB q) f q
      ∀ p ∈ D, |partialU D r p| ≤ 3/4 → ∀ {U V X s : ℝ},
      0 < U → U ≤ 1 → 0 < V → 1 ≤ X → X = U/V → 0 ≤ s →
      |partialV D (partialV D r) p| ≤ B/V →
      |partialV D (partialV D (partialV D r)) p| ≤ B/V^2 →
      (∀ f ∈ ({phi,G,bar} : Set (ℝ × ℝ → ℝ)),
        |f p| ≤ B*U^(-3:ℝ)*X^(s+3) ∧
        ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
          |((partialV D)^[a] ((partialU D)^[j] f)) p| ≤
            B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a) →
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)), ContDiffOn ℝ 3 f BE) ∧
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)),
        ∀ a j : ℕ, a+j ≤ 3 →
          |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤ C*U^(-9:ℝ)*X^(3*s+9) ∧
          |((partialV BE)^[a] ((partialU BE)^[j] f)) (chart p)| ≤
            C*U^(-9:ℝ)*X^(3*s+9)) := by
  obtain ⟨CF,hCF,Hframe⟩ := bondiFrame_from_sourceMajorant B hB
  let C := 64*CF^3
  have hCF0 : 0 < CF := lt_of_lt_of_le (by norm_num) hCF
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D Lambda O r phi hs hcompact hsections hclosure hP
    G bar chart BE inv phiB gammaB barB N p hp hQ U V X s hU hU1 hV hX hXV hS hh hj hsource
  have hPpos : ∀ q ∈ D, 0 < partialV D r q := by
    intro q hq
    linarith only [hP q hq]
  have hforward := Gt36.gt36_forward_regularity hs hPpos
  have hG : ContDiffOn ℝ 3 G D := hforward.2.1
  have hbar : ContDiffOn ℝ 3 bar D := hforward.2.2.1
  have hFrame : ∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)),
      ∀ a j : ℕ, a+j ≤ 3 →
        |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤ CF*U^(-3:ℝ)*X^(s+3) := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact Hframe hs.2.1 hcompact hsections hs.2.2.2.1 hs.2.2.2.2.1 hP p hp
        hU hU1 hV hX hXV hh hj (hsource phi (by simp)).1 (hsource phi (by simp)).2
    · exact Hframe hs.2.1 hcompact hsections hs.2.2.2.1 hG hP p hp
        hU hU1 hV hX hXV hh hj (hsource G (by simp)).1 (hsource G (by simp)).2
    · exact Hframe hs.2.1 hcompact hsections hs.2.2.2.1 hbar hP p hp
        hU hU1 hV hX hXV hh hj (hsource bar (by simp)).1 (hsource bar (by simp)).2
  exact bondiCoordinates_from_frameMajorant CF hCF hs hcompact hsections hclosure hPpos
    p hp hQ hU hU1 hX hS hFrame

end CriticalCollapse.RiEps
