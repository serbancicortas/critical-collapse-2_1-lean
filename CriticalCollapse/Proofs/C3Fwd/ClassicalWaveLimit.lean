module

public import CriticalCollapse.Proofs.C3Fwd.WaveLimit
public import CriticalCollapse.Proofs.C3Fwd.FirstJetLimits

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology Goursat

/-- Graph node P53G-CONV, actual reduced-system passage
(P52-GAPS L268–270): scalar first-jet limits of frozen double-null
solutions satisfy the full reduced wave system with the same radius
lower bound. All three derivative fields are the limit's actual frozen
within-domain partial derivatives. -/
theorem p53gConv_wave_of_first_limits
    {k : ℕ} {a b T Λ ε₀ r₀ : ℝ} (hab : a < b) (hT : 0 < T)
    (hε₀ : 0 < ε₀) (hr₀ : 0 < r₀)
    {Ω R P : ℝ → ℝ × ℝ → ℝ} {l r φ : ℝ × ℝ → ℝ}
    (hsol : ∀ ε ∈ Ioo 0 ε₀,
      IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T)
        (Ω ε) (R ε) (P ε))
    (hlower : ∀ ε ∈ Ioo 0 ε₀, ∀ p ∈ Icc a b ×ˢ Icc 0 T, r₀ ≤ R ε p)
    (hUL : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (fun p => Real.log (Ω ε p)) (Icc a b ×ˢ Icc 0 T))
      (iteratedFDerivWithin ℝ j l (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T))
    (hUR : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (R ε) (Icc a b ×ˢ Icc 0 T))
      (iteratedFDerivWithin ℝ j r (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T))
    (hUP : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (P ε) (Icc a b ×ˢ Icc 0 T))
      (iteratedFDerivWithin ℝ j φ (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T)) :
    let Q := Icc a b ×ˢ Icc 0 T
    IsC1WaveSolution Λ a b 0 T (fun p => (r p,l p,φ p))
      (fun p => (partialU Q r p,partialU Q l p,partialU Q φ p))
      (fun p => (partialV Q r p,partialV Q l p,partialV Q φ p)) ∧
      ∀ p ∈ Q, r₀ ≤ r p := by
  let Q := Icc a b ×ˢ Icc 0 T
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hR := p53gConv_first_jet_limits hQ hUR
  have hL := p53gConv_first_jet_limits hQ hUL
  have hP := p53gConv_first_jet_limits hQ hUP
  apply p53gConv_C1_wave_limit hab hT hε₀ hr₀
    (X := fun ε p => (R ε p,Real.log (Ω ε p),P ε p))
    (A := fun ε p => (partialU Q (R ε) p,partialU Q (fun p => Real.log (Ω ε p)) p,partialU Q (P ε) p))
    (B := fun ε p => (partialV Q (R ε) p,partialV Q (fun p => Real.log (Ω ε p)) p,partialV Q (P ε) p))
    _ hlower (p53gConv_uniform_prod hR.1 (p53gConv_uniform_prod hL.1 hP.1))
    (p53gConv_uniform_prod (hR.2 (1,0))
      (p53gConv_uniform_prod (hL.2 (1,0)) (hP.2 (1,0))))
    (p53gConv_uniform_prod (hR.2 (0,1))
      (p53gConv_uniform_prod (hL.2 (0,1)) (hP.2 (0,1))))
  intro ε hε
  have hs := hsol ε hε
  have hsq : IsDoubleNullSolution k Λ (uIcc a b ×ˢ uIcc 0 T)
      (Ω ε) (R ε) (P ε) := by
    simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hs
  have hh := isC1WaveSolution_of_doubleNull hr₀ hab.ne hT.ne hsq
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hlower ε hε)
  simpa only [Real.log_exp,uIcc_of_le hab.le,uIcc_of_le hT.le] using hh

/-- Graph node P53G-CONV, classical limit regularity
(P52-GAPS L268–273): a first-jet limit is classically Ck, with radius
C(k+1), from precisely the regularity of its two characteristic traces.
The proof applies landed GG-GOU to the derived wave solution; it does
not assume convergence of higher mixed derivatives. -/
theorem p53gConv_classical_wave_limit
    {k : ℕ} (hk : 2 ≤ k) {a b T Λ : ℝ} (hab : a < b) (hT : 0 < T)
    {l r φ : ℝ × ℝ → ℝ}
    (hwave : IsC1WaveSolution Λ a b 0 T (fun p => (r p,l p,φ p))
      (fun p => (partialU (Icc a b ×ˢ Icc 0 T) r p,
        partialU (Icc a b ×ˢ Icc 0 T) l p,partialU (Icc a b ×ˢ Icc 0 T) φ p))
      (fun p => (partialV (Icc a b ×ˢ Icc 0 T) r p,
        partialV (Icc a b ×ˢ Icc 0 T) l p,partialV (Icc a b ×ˢ Icc 0 T) φ p)))
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p)
    (hB : ContDiffOn ℝ k (fun u => (r (u,0),l (u,0),φ (u,0))) (Icc a b))
    (hL : ContDiffOn ℝ k (fun v => (r (a,v),l (a,v),φ (a,v))) (Icc 0 T))
    (hrB : ContDiffOn ℝ (k+1:ℕ) (fun u => r (u,0)) (Icc a b))
    (hrL : ContDiffOn ℝ (k+1:ℕ) (fun v => r (a,v)) (Icc 0 T)) :
    ContDiffOn ℝ k l (Icc a b ×ˢ Icc 0 T) ∧
      ContDiffOn ℝ (k+1:ℕ) r (Icc a b ×ˢ Icc 0 T) ∧
      ContDiffOn ℝ k φ (Icc a b ×ˢ Icc 0 T) := by
  have hreg := GGGou2.ggGou_regularity hab.ne hT.ne hwave
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hr) k hk
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hB)
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hL)
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hrB)
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hrL)
  simp only [uIcc_of_le hab.le,uIcc_of_le hT.le] at hreg
  exact ⟨hreg.1.snd.fst,hreg.2,hreg.1.snd.snd⟩

end CriticalCollapse.C3Fwd
