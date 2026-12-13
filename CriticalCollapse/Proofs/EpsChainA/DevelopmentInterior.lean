module

public import CriticalCollapse.Proofs.EpsChainA.DevelopmentChart
public import CriticalCollapse.Proofs.EpsChainA.DevelopmentRadius
public import CriticalCollapse.Proofs.Eps290.CanonicalRadius
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set DoubleNull

/-- P:future-non-collapsing-proposition#du-r-epsilon-interior (L2351–2352):
the exact integral and uniform quadratic error for an actual development of
the prescribed area datum, in both model coordinates and the constructed
source coordinates. One coefficient precedes the cone, scalar datum and
future development. The incoming normalization, source future chart and its
C2 solution are constructed, rather than required as additional premises. -/
theorem futureNonCollapsingProposition_duREpsilonInterior_development
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, 0 < c →
      c^2 = (2*(n : ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ (O r phi : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) O r phi →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) O r phi →
      ∀ eps ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, a < b →
      (∀ t ∈ Icc a b, (a,t) ∈ regionI c Λ uIn) →
      (∀ t ∈ Icc a b, 0 < partialV (regionI c Λ uIn) r (a,t)) →
      ∀ (R : ℝ) (psi : ℝ → ℝ),
      (∀ t ∈ Icc a b, r (a,t) ∈ Icc (0 : ℝ) R ∧ psi (r (a,t)) = (1-eps)*phi (a,t)) →
      ∀ (D : Set (ℝ × ℝ)) (OE rE phiE : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ R psi D OE rE phiE →
      let F := fun t => 2*r (a,t)
      let DS := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ (F p.1,F p.2) ∈ D}
      let OS := fun p : ℝ × ℝ => OE (F p.1,F p.2)*
        (derivWithin F (Icc a b) p.1*derivWithin F (Icc a b) p.2)
      let rS := fun p : ℝ × ℝ => rE (F p.1,F p.2)
      let phiS := fun p : ℝ × ℝ => phiE (F p.1,F p.2)
      IsDoubleNullSolution 2 Λ DS OS rS phiS ∧
      (∀ t ∈ Icc a b, (a,t) ∈ DS ∧ rS (a,t) = r (a,t) ∧ phiS (a,t) = (1-eps)*phi (a,t)) ∧
      ∀ v ∈ Icc a b,
        partialU DS rS (a,v) = partialU D rE (0,2*r (a,v)) ∧
        partialU DS rS (a,v) = -1/2+
          (∫ t in a..v, Λ/2*(2 : ℝ)^(eps*(2-eps))*
            (O (a,t)/partialV (regionI c Λ uIn) r (a,t))^((1-eps)^2)*
              r (a,t)*partialV (regionI c Λ uIn) r (a,t)) ∧
        |partialU DS rS (a,v)+1/2| ≤ C*|a|^2 := by
  obtain ⟨U,hU,C,hC,H⟩ := Eps290.futureNonCollapsingProposition_duREpsilonInterior_canonical n hn Λ hΛ
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc hcn uIn huIn O r phi hs hd eps heps a b hab hCone hPos R psi hData D OE rE phiE hDev
    F DS OS rS phiS
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hp := hCone a ha
  have hCenter := hd.2 (a,a) hp rfl
  have hO : O (a,a) = 1 := hCenter.2.2.2.2.1
  have hPv : partialV (regionI c Λ uIn) r (a,a) = 1/2 := hCenter.1
  have hr0 : r (a,a) = 0 := (hd.1 _ hp).2.mpr rfl
  have hFr : ContDiffOn ℝ 3 F (Icc a b) :=
    contDiffOn_const.mul (hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hCone)
  have hFd : ∀ t ∈ Icc a b,
      derivWithin F (Icc a b) t = 2*partialV (regionI c Λ uIn) r (a,t) := by
    intro t ht
    exact ((GammaCe.trace_hasDerivWithinAt hCone
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hCone t ht))).const_mul 2).derivWithin
        (uniqueDiffOn_Icc hab t ht)
  have hF : IsIncrDiffeoOn 3 F (Function.invFunOn F (Icc a b)) (Icc a b) (F '' Icc a b) :=
    Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      ⟨a,ha,b,hb,hab.ne⟩ hFr (by norm_num) (fun t ht => by rw [hFd t ht]; exact mul_pos (by norm_num) (hPos t ht))
  have hF0 : F a = 0 := by dsimp only [F]; rw [hr0,mul_zero]
  have hF1 : derivWithin F (Icc a b) a = 1 := by rw [hFd a ha,hPv]; norm_num
  have hreach : F b ≤ 2*R := by dsimp only [F]; linarith [(hData b hb).1.2]
  have hChart := development_sourceChart hDev hab hF hF0 hF1 hreach
  refine ⟨hChart.1,?_,?_⟩
  · intro t ht
    have hh := hChart.2.2.1 t ht
    refine ⟨hh.1,?_,?_⟩
    · simpa only [F,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh.2.1
    · have hh' : phiS (a,t) = psi (r (a,t)) := by
        simpa only [F,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh.2.2.1
      exact hh'.trans (hData t ht).2
  · intro v hv
    have hModel := development_incomingRadius_integral hab hs hDev hCone
      (fun t ht => (hData t ht).1) (fun t ht => (hData t ht).2) hPos hO hr0 hPv v hv
    have hDeriv := (hChart.2.2.1 v hv).2.2.2
    have hBound := H c hc hcn uIn huIn O r phi hs hd eps heps a v (hCone v hv)
    have heq : Eps290.incomingRadiusTrace a Λ eps
        (fun t => O (a,t)/partialV (regionI c Λ uIn) r (a,t))
        (fun t => r (a,t)) (fun t => partialV (regionI c Λ uIn) r (a,t)) v =
        partialU DS rS (a,v) := by
      rw [hDeriv,hModel]
      rfl
    refine ⟨hDeriv,hDeriv.trans hModel,?_⟩
    have hh := hBound.2
    rwa [heq] at hh

end CriticalCollapse.EpsChainA
