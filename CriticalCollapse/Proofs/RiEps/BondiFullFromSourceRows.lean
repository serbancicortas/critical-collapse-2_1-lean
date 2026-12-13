module

public import CriticalCollapse.Proofs.RiEps.BondiFullSourceCompletion

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- RIE-BCU: pass the normalized field rows and sharp coefficient
rows to the pointwise Bondi estimates using their common majorant. -/
theorem bondiFullC3_from_sourceRows (B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ},
      IsDoubleNullSolution 3 L D O r phi → IsCompact D →
      D ⊆ closure (interior D) →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) →
      ∀ p ∈ D, ∀ {U V X s A K N M F G H : ℝ},
      0 < U → U ≤ 1 → 0 < V → 1 ≤ X → X = U/V → 0 ≤ s →
      0 ≤ r p → r p ≤ U → |partialU D r p| ≤ 3/4 →
      (r p)^2*X^s ≤ T → r p*U*X^s ≤ T →
      A ≤ B → K ≤ B → N ≤ B → M ≤ B → F ≤ B → G ≤ B → H ≤ B →
      let gamma := fun q => O q/partialV D r q
      let bar := fun q => -2*partialU D r q
      |partialV D (partialV D r) p| ≤ A/V →
      |partialV D (partialV D (partialV D r)) p| ≤ A/V^2 →
      |gamma p| ≤ K*X^s → |partialU D gamma p| ≤ K*X^s/U →
      |partialV D phi p| ≤ A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) →
      |partialU D (partialV D phi) p| ≤ A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/U →
      |partialV D (partialV D phi) p| ≤ A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V →
      |partialV D (partialV D (partialV D phi)) p| ≤
        A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2 →
      |partialV D (partialU D (partialV D phi)) p| ≤
        A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/(U*V) →
      |partialU D (partialV D r) p| ≤ K*r p*X^s →
      |partialV D (partialU D (partialV D r)) p| ≤ K*X^(s+1) →
      |partialU D (partialU D r) p| ≤ N*U →
      |partialU D (partialU D (partialV D r)) p| ≤ M*X^s →
      |partialU D (partialU D (partialV D (partialV D r))) p| ≤ N*X^s/V →
      (|phi p| ≤ F*U^(-3:ℝ)*X^(s+3) ∧
        ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
          |((partialV D)^[a] ((partialU D)^[j] phi)) p| ≤
            F*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a) →
      (|gamma p| ≤ G*U^(-3:ℝ)*X^(s+3) ∧
        ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
          |((partialV D)^[a] ((partialU D)^[j] gamma)) p| ≤
            G*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a) →
      (|bar p| ≤ H*U^(-3:ℝ)*X^(s+3) ∧
        ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
          |((partialV D)^[a] ((partialU D)^[j] bar)) p| ≤
            H*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a) →
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let phiB := fun q => phi (inv q)
      let gammaB := fun q => gamma (inv q)
      let barB := fun q => bar (inv q)
      let Frame := fun f q => BondiConv2.bondiN BE (barB q) f q
      |partialV BE (partialV BE (Frame gammaB)) (chart p)| ≤ C*X^s/(U*V^2) ∧
      |partialV BE (partialV BE (Frame barB)) (chart p)| ≤ C*X^s/V ∧
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)),
        ∀ a j : ℕ, a+j ≤ 3 →
          |((partialV BE)^[a] (Frame^[j] f)) (chart p)| ≤ C*U^(-9:ℝ)*X^(3*s+9) ∧
          |((partialV BE)^[a] ((partialU BE)^[j] f)) (chart p)| ≤
            C*U^(-9:ℝ)*X^(3*s+9)) := by
  obtain ⟨C,hC,HC⟩ := bondiFullC3_from_primitiveRows B T hB hT
  refine ⟨C,hC,?_⟩
  intro D O r phi L hs hcompact hcl hsections hP p hp U V X s A K N M F G H
    hU hU1 hV hX hXV hs0 hr0 hrU hQ hr2 hrUX hAB hKB hNB hMB hFB hGB hHB
    gamma bar hh hj hg hgu ha hb hc hd he hk hell hruu hruuv hruuvv hf hgamma hbar
    chart BE inv phiB gammaB barB Frame
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have Hfields : ∀ a ∈ ({phi,gamma,bar} : Set (ℝ × ℝ → ℝ)),
      |a p| ≤ B*U^(-3:ℝ)*X^(s+3) ∧
      ∀ i j : ℕ, i+j ≤ 3 → 0 < i+j →
        |((partialV D)^[i] ((partialU D)^[j] a)) p| ≤
          B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^i := by
    intro a ha
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨hf.1.trans (by gcongr),fun i j hij hpos =>
        (hf.2 i j hij hpos).trans (by gcongr)⟩
    · exact ⟨hgamma.1.trans (by gcongr),fun i j hij hpos =>
        (hgamma.2 i j hij hpos).trans (by gcongr)⟩
    · exact ⟨hbar.1.trans (by gcongr),fun i j hij hpos =>
        (hbar.2 i j hij hpos).trans (by gcongr)⟩
  exact (HC hs hcompact hcl hsections hP p hp hU hU1 hV hX hXV hs0
    hr0 hrU hQ hr2 hrUX
    (hh.trans (by gcongr)) (hj.trans (by gcongr)) (hg.trans (by gcongr)) (hgu.trans (by gcongr))
    (ha.trans (by gcongr)) (hb.trans (by gcongr)) (hc.trans (by gcongr)) (hd.trans (by gcongr))
    (he.trans (by gcongr)) (hk.trans (by gcongr)) (hell.trans (by gcongr))
    (hruu.trans (by gcongr)) (hruuv.trans (by gcongr)) (hruuvv.trans (by gcongr)) Hfields).2

end CriticalCollapse.RiEps
